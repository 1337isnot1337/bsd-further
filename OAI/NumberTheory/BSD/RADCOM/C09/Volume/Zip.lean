/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Shrink

/-!
# Zero center via uniform star peeling
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Topology Classical

variable {ι : Type} {G : QGroup} {a : ℕ}

namespace Edges

variable (B : Edges ι Packet) (x : ι)

@[simp] lemma fee_away_self : (B.away x).fee x = 0 := by simp [fee]

lemma fee_away [Finite ι] :
    B.fee - atOne x (B.fee x) - (fun j => (B x j).mass) = (B.away x).fee := by
  funext j
  by_cases h : j = x
  · simp [h]
  simpa [h, fee_erase, -erase_away] using congrFun (congrArg Edges.fee (B.erase_away x).symm) ⟨j,h⟩

end Edges

namespace Sky

/--
Uniform star comparison at fixed actual width. Both error terms are
volumes over the same isolated base, so the induction below applies directly.
-/
class Zip (S : Sky G a) : Prop where
  step
    {ι : Type} [Finite ι] (B : Edges ι Packet) (x : ι) (n : ℕ) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Edges ι Packet) (w : ι → ℝ),
      w x = u →
      let w' := w - (fun j => (A x j).mass)
      let m := S.raw ((B.away x + A.away x).profile G) w'
      S.raw ((B + A).profile G) w ≤
        S.raw ((B.shrink n + A.away x).profile G) w' + ε * m +
        C * (m - S.raw ((B.away x + A).profile G) w)

variable (S : Sky G a) [S.Basic] [Fintype ι] [S.Layered] [S.Zip] [S.ShrinkLaw]

private lemma zero_aux (r : ι → ℕ) (s : Finset ι)
    (B : Edges ι Packet) (k : ι → ℝ) (A : ℕ → Edges ι Packet)
    (hp : ∀ i j, Tendsto (fun e => S.p (A e i j)) atTop (𝓝 0))
    (hc : ∀ i j, r i ≤ r j → Tendsto (fun e => (A e i j).comass) atTop (𝓝 0))
    (hs : ∀ i ∉ s, ∀ j e, A e i j = 0) :
    Tendsto (fun e => S.v (B + A e) k) atTop (𝓝 (S.v B k)) := by
  induction s using Finset.strongInductionOn generalizing B k A with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with h|h
  · have eA (e) : A e = 0 := by
      ext i j
      exact hs i (by simp [h]) j e
    simp [eA]
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image s r h
  rcases le_or_gt (k x) 0 with hk|hk
  · simp [S.v_vanish _ hk]
  have tp : Tendsto (fun e => 2 * ∑ j : {i // i ≠ x}, S.p (A e j x)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => hp (j : {i // i ≠ x}) x).const_mul 2
  have away (D : Edges ι Packet) (w : ι → ℝ) :
      Tendsto (fun e => S.v (D + (A e).away x) w) atTop (𝓝 (S.v D w)) := by
    apply ih _ (Finset.erase_ssubset hx)
    · intro i j
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hp i j
    · intro i j hij
      by_cases g : i = x ∨ j = x
      · simp [Edges.away_apply, g]
      · simpa only [Edges.away_apply, ite_eq_right g] using hc i j hij
    · intro i hi j e
      by_cases g : i = x
      · simp [g]
      simp [Finset.mem_erase, g] at hi
      simp [Edges.away_apply, hs i hi]
  apply tendsto_order.2
  constructor
  · intro a ha
    have low := (away B k).sub ((tp.mul_const (budget k)).mul_const (Real.exp 1))
    rw [zero_mul, zero_mul, sub_zero] at low
    filter_upwards [low.eventually (lt_mem_nhds ha)] with e he
    exact he.trans_le (sub_le_comm.mp (S.add_star_bound B (A e) k x))
  intro a ha
  let w := k + B.fee
  have shrink := ShrinkLaw.raw_shrink (S := S) B w
  simp only [w, raw_profile, add_sub_cancel_right] at shrink
  obtain ⟨n,hn⟩ := (shrink.eventually (gt_mem_nhds ha)).exists
  let k' := w - (B.shrink n).fee
  change S.v (B.shrink n) k' < a at hn
  have tf : Tendsto (fun e => (A e).fee x) atTop (𝓝 0) := by
    simp_rw [Edges.fee_eq]
    have tj (j) : Tendsto (fun e => (A e j x).mass) atTop (𝓝 0) := by
      by_cases hj : j ∈ s
      · simpa only [← Packet.mass_star, Edges.flip] using hc x j (hmin j hj)
      · simp [hs j hj]
    simpa using tendsto_finsetSum Finset.univ fun j _ => tj j
  let l := w - (B.away x).fee
  have hu : 0 < w x := add_pos_of_pos_of_nonneg hk (B.fee_nonneg x)
  obtain ⟨ε,hε,hε'⟩ := exists_between (div_pos (sub_pos.mpr hn) (budget_pos l))
  have hgap := lt_sub_iff_add_lt'.mp ((lt_div_iff₀ (budget_pos l)).mp hε')
  obtain ⟨C,hC,h⟩ := Zip.step (S := S) B x n hu hε
  -- The star estimate pays exactly the isolation error. The only induction
  -- hypothesis needed in this direction is the one at the shrunken graph.
  have t := ((tp.mul_const (budget l)).mul_const (Real.exp 1)).add
    (tf.mul_const (budget (verase l x)))
  have limit := (((away (B.shrink n) k').add_const (ε * budget l)).add (t.const_mul C)).add
    (tf.mul_const (budget (verase k x)))
  simp only [zero_mul, add_zero, mul_zero] at limit
  filter_upwards [limit.eventually (gt_mem_nhds hgap)] with e he
  let P := A e
  have sec (D : Edges ι Packet) (v) := (S.v_secant_sub D v x (P.fee_nonneg x)).2.trans
    (mul_le_mul_of_nonneg_left (S.v_budget _ _) (P.fee_nonneg x))
  refine lt_of_le_of_lt ?_ he
  -- Fix actual width at x. This costs a single fee correction in the effective
  -- widths, bounded by the secant estimate for either background.
  let z := w - atOne x (P.fee x) + P.fee
  have hs := h P z (by simp [z])
  have hw : z - (fun j => (P x j).mass) = w + (P.away x).fee := by
    rw [← P.fee_away]; unfold z; abel
  have hw' (D : Edges ι Packet) : z - (D + P).fee = w - D.fee - atOne x (P.fee x) := by
    rw [Edges.fee_add]; unfold z; abel
  simp only [hw, raw_profile, hw'] at hs
  simp only [Edges.fee_add, add_sub_add_right_eq_sub] at hs
  rw [show w - B.fee = k from add_sub_cancel_right ..] at hs
  linear_combination hs + sec (B + P) k + ε * S.v_budget (B.away x + P.away x) l +
    C * (S.add_star_bound (B.away x) P l x + sec (B.away x + P) l)

theorem zip_zeroCenter
    {κ : Type} [Finite κ]
    (B : Edges κ Packet) (k : κ → ℝ)
    (r : κ → ℕ) (A : ℕ → Edges κ Packet)
    (he : Tendsto (fun n => (A n).err r) atTop (𝓝 0)) (hzero : ∀ n i j, (A n i j).q = 0)
    : Tendsto (fun n => S.v (B + A n) k) atTop (𝓝 (S.v B k)) := by
  let := Fintype.ofFinite κ
  obtain ⟨hd, hc⟩ := (Edges.tendsto_err_iff ..).mp he
  apply S.zero_aux r Finset.univ B k A _ hc (by simp)
  intro i j
  simpa [p, hzero] using (hd i j).const_mul (Real.sqrt S.C)

end Sky
end OAI.NumberTheory.BSD.RADCOM.C09
