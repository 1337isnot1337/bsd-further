/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.ProbeLine
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Center.SolveBase

/-!
# Monotonicity in the widths and loss estimates after centering
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Filter
open scoped Topology

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

section
variable [S.Laws]

public lemma probeLoss_width [Finite ι] (B : Edges ι Packet)
    {k l : ι → ℝ} (h : k ≤ l) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    S.probeLoss B k p t ≤ S.probeLoss B l p t := by
  let := Fintype.ofFinite ι
  apply neg_le_neg_iff.mp
  suffices h' : -S.probeLoss B (k+(l-k)) p t ≤ -S.probeLoss B k p t + ∑ _ : ι, (0:ℝ) by
    simpa using h'
  refine many_steps (fun k => -S.probeLoss B k p t) _ _ (fun w i => ?_) _
  have hi := Laws.projectTwo (S := S) B w i p ((sub_nonneg.mpr h) i) le_rfl ht
  rw [sub_zero, S.v_aug_zero_width, mul_zero, add_zero] at hi
  unfold probeLoss
  linarith only [hi]

end

public section

section
variable [Fintype ι]

@[expose]
def charge (x : QCol ι) (p : ι → Packet) : ℝ :=
  ∑ i, (Real.sqrt a * ‖star (p i).q - x i ()‖ + Real.sqrt S.C * (p i).δ)

@[simp] lemma charge_zero (p : ι → Packet) : S.charge 0 p = ∑ i, S.p (p i) := by
  simp [charge, Sky.p]

@[simp] lemma charge_empty (x : QCol ι) :
    S.charge x 0 = Real.sqrt a * ∑ i, ‖x i ()‖ := by
  simp [charge, Finset.mul_sum]

lemma tendsto_charge_add {l : Filter α} {p : α → ι → Packet} {x : QCol ι}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    (y : QCol ι) (p' : ι → Packet) :
    Tendsto (fun n => S.charge y (p n + p')) l (𝓝 (S.charge (y-x) p')) := by
  unfold charge
  refine tendsto_finsetSum _ fun i _ => Tendsto.add
    (Tendsto.const_mul _ (Tendsto.norm ?_)) (Tendsto.const_mul _ ?_)
  · simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      ((hq i).add_const (star (p' i).q)).sub_const (y i ())
  · simpa using (hδ i).add_const (p' i).δ

lemma tendsto_p_add {l : Filter α} {p : α → ι → Packet} {r s} {x : QCol ι}
    (hp : ProbeLines l r s p x) (p' : ι → Packet) :
    Tendsto (fun n => ∑ i, S.p ((p n + p') i)) l (𝓝 (S.charge (-x) p')) := by
  simpa only [charge_zero, zero_sub] using S.tendsto_charge_add
    (fun i => (hp i).entry) (fun i => (hp i).error) 0 p'

end

variable [S.Laws]

lemma tendsto_probeLoss [Finite ι] (B : Edges ι Packet)
    {l : Filter α} {r A k} {D : HMat ι} (h : Centering a l r A k D)
    {s p x} (hp : ProbeLines l r s p x) (t : ℝ) :
    Tendsto (fun n => S.probeLoss (B + A n) (k n) (p n) t) l (𝓝 (S.loss B D x t)) :=
  ((h.vol S B).const_mul _).sub (h.probe_vol hp t S B)

include S in
lemma recoverProbe [Finite ι] (D : HMat ι) (x : QCol ι) :
    ∃ r A s p, Centering a (atTop : Filter ℕ) r A (fun _ => widths a D) D ∧
      ProbeLines (atTop : Filter ℕ) r s p x := by
  obtain ⟨r,A,h⟩ := S.recoverD D
  obtain ⟨s,hs⟩ := exists_higher_rank r
  obtain ⟨p,hp⟩ := ProbeLines.exists_forward x hs
  exact ⟨_,_,_,_,h,hp⟩

variable (B : Edges ι Packet) (D : HMat ι) (x : QCol ι)

lemma loss_bound [Fintype ι] {t : ℝ} (ht : 0 ≤ t) :
    S.loss B D x t ≤ budget (widths a D) * Real.exp 1 *
      (Real.sqrt a * ∑ i, ‖x i ()‖)^2 := by
  obtain ⟨_,_,_,p,h,hp⟩ := S.recoverProbe D x
  have hc : Tendsto (fun n => ∑ i, S.p (p n i)) atTop (𝓝 (Real.sqrt a * ∑ i, ‖x i ()‖)) := by
    simpa using S.tendsto_p_add hp 0
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp t) ((hc.pow 2).const_mul _)
    fun _ => S.probeLoss_bound _ _ _ ht

section
variable [Finite ι]

public lemma loss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.loss B D x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact ge_of_tendsto' (S.tendsto_probeLoss B h hp t) fun _ => S.probeLoss_nonneg _ _ _ ht

public lemma loss_monotone : Monotone (S.loss B D x) := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact fun _ _ hle => le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B h hp _)
    (S.tendsto_probeLoss B h hp _) fun _ => S.probeLoss_mono _ _ _ hle

lemma loss_width {k l : ι → ℝ} (hkl : k ≤ l) {t : ℝ} (ht : 0 ≤ t) :
    S.loss B (D + wdiag a k) x t ≤ S.loss B (D + wdiag a l) x t := by
  obtain ⟨_,_,_,_,h,hp⟩ := S.recoverProbe D x
  exact le_of_tendsto_of_tendsto' (S.tendsto_probeLoss B (h.shift_const k) hp t)
    (S.tendsto_probeLoss B (h.shift_const l) hp t) fun _ =>
      S.probeLoss_width _ (add_le_add_right hkl _) _ ht

public lemma loss_le_rate {t : ℝ} (ht : 0 ≤ t) : S.loss B D x t ≤ S.rate B D x := by
  let := Fintype.ofFinite ι
  have hb : BddAbove (Set.range (fun s : Set.Ici (0:ℝ) => S.loss B D x s)) :=
    ⟨_, by rintro _ ⟨s,rfl⟩; exact S.loss_bound _ _ _ s.2⟩
  exact le_ciSup hb ⟨t,ht⟩

public lemma rate_nonneg : 0 ≤ S.rate B D x :=
  (S.loss_nonneg B D x le_rfl).trans (S.loss_le_rate B D x le_rfl)

public lemma tendsto_loss : Tendsto (S.loss B D x) atTop (𝓝 (S.rate B D x)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup hb
    filter_upwards [eventually_ge_atTop (t:ℝ)] with _ hs
    exact ht.trans_le (S.loss_monotone B D x hs)
  · intro b hb
    filter_upwards [eventually_ge_atTop 0] with _ hs
    exact lt_of_le_of_lt (S.loss_le_rate B D x hs) hb

end

/-- Controlling raw losses by centered ones and discrepancies, uniformly in
the probe width. To prove this we add `q' + p` to `q`, where the q and q'
columns center at `x` and `-x` respectively. -/
lemma raw_le_loss [Fintype ι] (k : ι → ℝ) (p : ι → Packet) {t : ℝ} (ht : 0 ≤ t) :
    √(S.probeLoss B k p t) ≤ √(S.loss B (wdiag a k) x t) +
      √(budget k * Real.exp 1) * S.charge x p := by
  have hr : ∀ _ : ι, (0:ℕ) < 1 := fun _ => Nat.zero_lt_succ _
  obtain ⟨q,hq⟩ := ProbeLines.exists_forward x (r := 0) hr
  obtain ⟨q',hq'⟩ := ProbeLines.exists_forward (-x) (r := 0) hr
  have hqq : ProbeLines atTop 0 1 (fun n => q n + q' n) 0 := by
    intro i
    constructor
    · simpa using (hq i).entry.add (hq' i).entry
    · simpa using (hq i).error.add (hq' i).error
    · exact fun h => by simpa using ((hq i).comass h).add ((hq' i).comass h)
    · exact fun h => ((hr i).not_ge h).elim
  have h : Centering a (atTop : Filter ℕ) 0 0 (fun _ => k) (wdiag a k) :=
    .zero_edges tendsto_const_nhds
  have h₁ := S.tendsto_probeLoss B h hq t
  simp only [Pi.zero_apply,add_zero] at h₁
  have h₂ := S.tendsto_p_add hq' p
  rw [neg_neg] at h₂
  have h₃ : Tendsto (fun n => S.probeLoss B k (q n + (q' n + p)) t) atTop
      (𝓝 (S.probeLoss B k p t)) := by
    unfold probeLoss
    refine tendsto_const_nhds.sub ?_
    have hv := (h.probe hqq t).vol S (B.aug p)
    rw [← wdiag_vaug, S.center_wdiag] at hv
    simpa only [← Edges.aug_add, Pi.zero_apply, add_zero,
      add_comm p, add_assoc] using hv
  exact le_of_tendsto_of_tendsto' h₃.sqrt (h₁.sqrt.add (h₂.const_mul _))
    fun _ => S.sqrt_probeLoss_add _ _ _ _ ht

end
end OAI.NumberTheory.BSD.RADCOM.C09.Sky
