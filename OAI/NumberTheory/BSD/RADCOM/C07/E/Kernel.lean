/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Cost

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

/-- Specialized slot kernel. -/
def locSlotKer (p : Nat.Primes) (d : ℝ) (B : Box) (w : ℝ) (P : Profile G) : W.C.Cut :=
  (W.place p).spec d (F.fam.S B w) (F.slotKer B w P)

structure LocalLaw (p : Nat.Primes) (d : ℝ) : Prop where
  le (B w P) : F.locSlotKer p d B w P ≤ ((W.place p).red d (F.fam.S B w)).full
  zero (B w) : F.locSlotKer p d B w 0 = ((W.place p).red d (F.fam.S B w)).full
  box (B w) : F.locSlotKer p d B w B.profile = ⊥
  piece (B w P) {E} (hE : MeasurableSet E)
    : F.locSlotKer p d B w (P.piece E) = (F.loc p d B w E).comap (F.locSlotKer p d B w P)
  sup (B w P Q) : F.locSlotKer p d B w (P ⊔ Q) = F.locSlotKer p d B w P ⊓ F.locSlotKer p d B w Q
  inf (B w P Q) : F.locSlotKer p d B w (P ⊓ Q) = F.locSlotKer p d B w P ⊔ F.locSlotKer p d B w Q
  anti (B w) : Antitone (F.locSlotKer p d B w)
  res {B A : Box} (h : A ≤ B) (w P)
    : ((W.place p).redArr d (F.fam.res B A w)).comap (F.locSlotKer p d A w P)
      = F.locSlotKer p d B w (P ⊓ A.profile)
  eval (B w P)
    : ((W.place p).redArr d (F.fam.eval B w)).map ((W.place p).spec d (F.fam.T w) (F.ker w P))
      ≤ F.locSlotKer p d B w P

namespace KernelLaw

variable {F} (h : F.KernelLaw) {P Q : Profile G} {B : Box} {w : ℝ}

lemma slotKer_clip (_h : F.KernelLaw) (B w P) :
    F.slotKer B w (P ⊓ B.profile) = F.slotKer B w P :=
  Valid.slotKer_clip B w P

include h

lemma test_zero : F.Test 0 :=
  ⟨h.regular_zero, lowerSemicontinuous_const⟩

lemma test_box (B : Box) : F.Test B.profile :=
  ⟨h.regular_box B, B.lsc_profile⟩

lemma test_sup (hP : F.Test P) (hQ : F.Test Q) : F.Test (P ⊔ Q) :=
  ⟨h.regular_sup hP.regular hQ.regular, LowerSemicontinuous.sup hP.lsc hQ.lsc⟩

lemma test_inf (hP : F.Test P) (hQ : F.Test Q) : F.Test (P ⊓ Q) :=
  ⟨h.regular_inf hP.regular hQ.regular, LowerSemicontinuous.inf hP.lsc hQ.lsc⟩

lemma h_ne_top (hP : F.Regular P) (w : ℝ) : F.h w P ≠ ⊤ :=
  F.h_ne_top.mpr (h.reg_ker hP w)

lemma regular_of_h_ne_top (hi : F.Interpolates) (hw : P.mass < w)
    (ht : F.h w P ≠ ⊤) : F.Regular P :=
  h.regular_of_ker hi hw (F.h_ne_top.mp ht)

lemma regular_of_charge_ne_top (hb : P ≤ B.profile) (ht : F.charge B w P ≠ ⊤) :
    F.Regular P :=
  h.regular_of_slot hb (F.charge_ne_top.mp ht)

lemma charge_nonneg (hw : B.mass ≤ w) (P : Profile G) : 0 ≤ F.charge B w P := by
  have le := (h.h_nonneg ..).trans
    (h.h_le_charge (P := P ⊓ B.profile) inf_le_right hw)
  unfold charge at *
  rwa [h.slotKer_clip] at le

lemma ker_of_le_box (hb : P ≤ B.profile) (w : ℝ) :
    F.ker w P = (W.η.arr (F.fam.eval B w)).comap (F.slotKer B w P) := by
  rw [← h.ker_clip, inf_eq_left.mpr hb]

lemma slotKer_subbox {A : Box} (ha : A ≤ B) (w : ℝ) :
    F.slotKer B w A.profile = (W.η.arr (F.fam.res B A w)).ker := by
  simpa only [Sheet.Arr.ker, h.slotKer_box, inf_idem] using (h.slotKer_res ha w A.profile).symm

lemma slotKer_proj (B : Box) (w : ℝ) {E} (hE : MeasurableSet E) :
    F.slotKer B w (B.profile.piece E) = (F.proj B w E).ker := by
  rw [h.slotKer_piece _ _ _ hE, h.slotKer_box]; rfl

end KernelLaw

open Filter Topology

/--
In a full restriction family, tape costs recover charges by
taking large-width asymptotics. Use with affine degree.
-/
theorem KernelLaw.tendsto_h_sub
    {F} (h : KernelLaw (W := W) (S := S) (G := G) F) (full : F.fam.IsRF S)
    {B : Box} {P} (hb : P ≤ B.profile)
    {c : EReal} {f : ℝ → ℝ} (ha : ∀ w, F.charge B w P = c + ↑(f w))
    : Tendsto (fun w => F.h w P - ↑(f w)) atTop (𝓝 c) := by
  let err w := F.fam.defect B w / F.fam.ρ
  have he : Tendsto (fun w => (- err w : ℝ)) atTop (𝓝 0) := by
    simpa [err] using ((full.full B).div_const F.fam.ρ).neg
  have hl : Tendsto (fun w => c - ↑(err w)) atTop (𝓝 c) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (EReal.continuousAt_add (p := (c, ↑(0 : ℝ))) (by simp) (by simp)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr he))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.le_sub_iff_add_le (by simp) (by simp), sub_eq_add_neg, add_right_comm, ← ha,
      ← sub_eq_add_neg, EReal.sub_le_iff_le_add (by simp) (by simp)]
    exact h.charge_le hb hw
  · filter_upwards [eventually_ge_atTop B.mass] with w hw
    rw [EReal.sub_le_iff_le_add (by simp) (by simp), ← ha]
    exact h.h_le_charge hb hw

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
