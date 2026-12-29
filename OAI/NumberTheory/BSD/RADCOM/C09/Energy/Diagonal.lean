/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

namespace Diagonal

variable (P Q : Profile G)

/-- Divide the height into `n + 1` equal parts. -/
private def part (P : Profile G) (n : ℕ) : Profile G := P.scale (n + 1 : ℝ)⁻¹

private lemma le_part (z : Z G) (t : ℝ) (n : ℕ) :
    t ≤ part P n z ↔ t * (n + 1 : ℝ) ≤ P z := by
  rw [part, Profile.scale_apply_of_nonneg _ (by positivity),
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)]

/-- At zero remaining parts no Q bound is imposed. -/
private def cap (P Q : Profile G) : ℕ → Profile G
  | 0 => P + Q
  | j+1 => part Q j

private lemma part_le (n : ℕ) : part P n ≤ P + Q := by
  have h : part P n ≤ P.scale 1 := P.scale_mono_right (by exact inv_le_one_of_one_le₀ (by simp))
  rw [Profile.scale_one] at h
  exact fun z => (h z).trans (le_add_of_nonneg_right (Q.nonneg z))

private lemma cap_step (j : ℕ) : part Q j ≤ cap P Q j := by
  cases j with
  | zero => simpa [cap, add_comm] using part_le Q P 0
  | succ j => exact Q.scale_mono_right (by gcongr; omega)

private lemma height (z : Z G) (t : ℝ) (j : ℕ) (h : t ≤ cap P Q j z) : t * j ≤ Q z := by
  cases j with
  | zero => simpa using Q.nonneg z
  | succ j => simpa using (le_part Q z t j).mp h

private def cell (n j : ℕ) := part P n ⊓ cap P Q j

/-- Interior terms carried from one row to the next. -/
private def credit (M : Model B G) (P Q : Profile G) : ℕ → ℕ → EReal
  | 0, _ => 0
  | n+1, j => credit M P Q n (j+1) + M.A (cell P Q n j)

variable {P Q} {I : Band} (hp : Local I P) (hq : Local I Q) (m : Model B G)
include hp hq

private lemma local_cap (j : ℕ) : Local I (cap P Q j) := by
  cases j with
  | zero => exact hp.add hq
  | succ => exact hq.scale _

private lemma credit_nonneg (n j : ℕ) : 0 ≤ credit m P Q n j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (ih _) (m.A_nonneg ((hp.scale _).inf (local_cap hp hq _)))

/-- Sweep a row from the Q-axis. Every step consumes a cell and credits
the next row with its overlap. A single part of slack suffices to fill
the available height, subject to the remaining Q cap. -/
private lemma sweep (n j : ℕ) :
    ∃ R : Profile G, Local I R ∧
      m.A R + credit m P Q n (j+1) ≤ m.A (cap P Q (n+j)) + credit m P Q n j ∧
      ∀ z t, (t ≤ R z → t ≤ cap P Q j z ∧ t * (n + (j : ℝ)) ≤ (P+Q) z) ∧
        (t ≤ cap P Q j z → t * (n + (j : ℝ) + 1) ≤ (P+Q) z → t ≤ R z) := by
  induction n generalizing j with
  | zero =>
    refine ⟨_, local_cap hp hq j, by simp [credit], fun z t => ?_⟩
    simp only [Nat.cast_zero, zero_add, Profile.add_apply]
    exact ⟨fun h => ⟨h, by linarith [P.nonneg z, height P Q z t j h]⟩, fun h _ => h⟩
  | succ n ih =>
    obtain ⟨R, hR, hc, b⟩ := ih (j+1)
    have hQ : cap P Q (j+1) ≤ cap P Q j := cap_step P Q j
    have overlap : R ⊓ cell P Q n j = cell P Q n (j+1) := by
      ext z
      refine eq_of_forall_le_iff fun t => ?_
      simp only [cell, Profile.inf_apply, le_inf_iff]
      refine ⟨fun h => ⟨h.2.1, ((b z t).1 h.1).1⟩,
        fun h => ⟨(b z t).2 h.2 ?_, h.1, h.2.trans (hQ z)⟩⟩
      rw [Profile.add_apply]
      have h' := height P Q z t (j+1) h.2
      linarith [(le_part ..).mp h.1]
    have hC : Local I (cell P Q n j) := (hp.scale _).inf (local_cap hp hq _)
    refine ⟨_, hR.sup hC, ?_, fun z t => ?_⟩
    · have l := m.A_lattice hR hC
      rw [overlap] at l
      rw [credit, credit, add_comm (credit ..), ← add_assoc, Nat.succ_add n j]
      refine (add_le_add_left l _).trans ?_
      rw [add_right_comm, ← add_assoc]
      exact add_le_add_left hc _
    · specialize b z t
      rw [Profile.sup_apply, cell, Profile.inf_apply, le_sup_iff, le_inf_iff]
      simp only [Nat.cast_succ, Profile.add_apply] at b ⊢
      constructor
      · rintro (h | ⟨hp,hq⟩)
        · exact ⟨(b.1 h).1.trans (hQ z), by linarith [(b.1 h).2]⟩
        · exact ⟨hq, by linarith [(le_part ..).mp hp, height P Q z t j hq]⟩
      · intro hq h
        rcases le_or_gt (t * (n+1 : ℝ)) (P z) with p|p
        · exact .inr ⟨(le_part ..).mpr p, hq⟩
        · exact .inl (b.2 ((le_part Q z t j).mpr (by linarith)) (by linarith))

omit hp hq
variable {m} {a b : ℝ} (hP : m.Can I P a) (hQ : m.Can I Q b)
include hP hQ

lemma bound_add : m.A (P+Q) ≤ ↑(a+b : ℝ) := by
  choose S hs hc k using fun n : ℕ => sweep hP.toLocal hQ.toLocal m (n+1) 0
  have pay (n : ℕ) : m.A (S n) + credit m P Q (n+1) 1 ≤
      credit m P Q n 1 + ↑((a+b)/(n+1 : ℝ)) := by
    refine (hc n).trans ?_
    have p : part P n ≤ cap P Q 0 := part_le P Q n
    rw [credit, cell, inf_eq_left.mpr p, add_left_comm]
    apply add_le_add_right
    have h : 0 ≤ (n+1 : ℝ)⁻¹ := by positivity
    refine (add_le_add (hQ.scale h).bound (hP.scale h).bound).trans_eq ?_
    rw [← EReal.coe_add]
    congr 1
    ring
  simp only [cap, Nat.cast_succ, Nat.cast_zero, add_zero, add_assoc, one_add_one_eq_two] at k
  let f (n : ℕ) := (S n).scale (n+1)
  have le n : f n ≤ P+Q := by
    intro z
    unfold f
    rw [Profile.scale_apply_of_nonneg _ (by positivity), mul_comm]
    exact ((k n z _).1 le_rfl).2
  have lim : Tendsto f atTop (𝓝 (P+Q)) := by
    apply Profile.tendsto_of_dominated _ _ le
    intro z
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hl := tendsto_const_nhds (x := (P+Q) z) |>.sub (ht.const_div_atTop ((P+Q) z))
    rw [sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
      (fun n => le n z)
    intro n
    dsimp only [f]
    rw [Profile.scale_apply_of_nonneg _ (by positivity)]
    have h := div_mul_cancel₀ ((P+Q) z) (by positivity : (n+2 : ℝ) ≠ 0)
    have low := (k n z _).2 (div_le_self ((P+Q).nonneg z) (by linarith)) h.le
    linarith [mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ (n:ℝ)+1)]
  -- An excess in the limiting price would drain the nonnegative credit
  -- by a fixed multiple of the harmonic series.
  by_contra! h
  obtain ⟨d,hd,hbad⟩ := EReal.exists_between_coe_real h
  obtain ⟨N,hN⟩ := eventually_atTop.1 <| m.A_lsc (hP.toLocal.add hQ.toLocal)
    (fun n => (hs n).scale _) lim (fun n z => (le n z).trans ((P+Q).le_height z)) hbad
  have lower (n : ℕ) (hn : N ≤ n) : ↑(d/(n+1 : ℝ)) ≤ m.A (S n) := by
    by_contra! h
    apply (hN n hn).not_ge
    rw [m.A_scale (hs n) (by positivity)]
    refine (mul_le_mul_of_nonneg_left h.le (EReal.coe_nonneg.mpr (by positivity))).trans_eq ?_
    rw [← EReal.coe_mul, mul_div_cancel₀ _ (by positivity)]
  have bounded (n : ℕ) : ∃ c : ℝ, credit m P Q n 1 ≤ ↑c := by
    induction n with
    | zero => exact ⟨0, by simp [credit]⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨c + (a+b)/(n+1 : ℝ), ?_⟩
      rw [EReal.coe_add]
      exact (le_add_of_nonneg_left (m.A_nonneg (hs n))).trans
        ((pay n).trans (add_le_add_left hc _))
  obtain ⟨c,hc⟩ := bounded N
  let e := d - (a+b)
  have he : 0 < e := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hd)
  let f (n : ℕ) := e * ∑ i ∈ Finset.range n, 1/(i+1 : ℝ)
  let K := c + f N
  have hb (n : ℕ) (hn : N ≤ n) : credit m P Q n 1 ≤ ↑(K - f n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => simpa [K] using hc
    | succ n hn ih =>
      rw [← (EReal.addLECancellable_coe (d/(n+1 : ℝ))).add_le_add_iff_right, add_comm]
      refine (add_le_add_left (lower n hn) _).trans ((pay n).trans ?_)
      refine (add_le_add_left ih _).trans_eq ?_
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      simp only [f, Finset.sum_range_succ, e]
      ring
  have ht : Tendsto f atTop atTop :=
    (tendsto_const_mul_atTop_of_pos he).mpr Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,hn,hf⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop K))).exists
  exact hf.not_ge (sub_nonneg.mp (EReal.coe_nonneg.mp
    ((credit_nonneg hP.toLocal hQ.toLocal m n 1).trans (hb n hn))))

end Diagonal

namespace Model.Can

variable {m : Model B G} {I : Band}

/-- Square price is subadditive. -/
theorem add {P Q : Profile G} {a b : ℝ} (hP : m.Can I P a) (hQ : m.Can I Q b)
    : m.Can I (P + Q) (a + b) :=
  ⟨hP.toLocal.add hQ.toLocal, Diagonal.bound_add hP hQ⟩

end Model.Can
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
