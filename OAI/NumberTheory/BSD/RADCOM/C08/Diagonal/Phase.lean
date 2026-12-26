/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
public import OAI.NumberTheory.BSD.RADCOM.C07.E.InputProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelProof

/-!
# Universal price for phase RFs, before fullness
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull

variable
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)

include h

private theorem bridge
    : R.rotor.HasTapes ∧ (∀ w, ∀ {P : Profile G}, P.Lsc → F.h w P = R.rotor.price.cost w P)
      ∧ (∀ {P : Profile G}, F.Test P ↔ R.rotor.price.Regular P) := by
  have : R.rotor.Law := Rotation.rotor_law h.rotation_haar
  have ht : R.rotor.HasTapes := by
    constructor
    intro w hw
    have hp := inv_pos.mpr (h.input w).ρ_pos
    obtain ⟨A, -, -, hA, -, hr, -⟩ := Coh.Scaled.exists_scale (W := W) _ hp
    refine ⟨_, (h.input w).amplify hA (hr.symm ▸ hp), ?_, ?_⟩
    · exact max_eq_left hw
    · rw [Kernel.amplify_ρ, hr, inv_mul_cancel₀ (h.input w).ρ_pos.ne']
  have he (w) {P} (hp : Profile.Lsc P) : F.h w P = R.rotor.price.cost w P := by
    rw [← (h.input w).cost_eq_of_width hp rfl]
    by_cases hr : W.Reg (F.fam.T w) (F.ker w P)
    · rw [h.k.h_eq hr, (F.kernel w).cost_of_reg hr]
      rfl
    · rw [not_ne_iff.mp (F.h_ne_top.not.mpr hr),
        not_ne_iff.mp ((F.kernel w).cost_ne_top.not.mpr hr)]
  refine ⟨ht, he, fun {P} => ⟨fun t => ⟨t.lsc, ?_⟩, fun r => ⟨?_, r.lsc⟩⟩⟩
  · intro w
    rw [← he w t.lsc]
    exact h.k.h_ne_top t.regular w
  · obtain ⟨w, hw⟩ := exists_gt P.mass
    exact h.k.regular_of_h_ne_top h.interpolates hw (by rw [he w r.lsc]; exact r.finite w)

public theorem hasTapes : R.rotor.HasTapes := (bridge h).1

public theorem h_eq_price (w) {P : Profile G} (hP : P.Lsc) : F.h w P = R.rotor.price.cost w P :=
  (bridge h).2.1 _ hP

public theorem test_iff {P : Profile G} : F.Test P ↔ R.rotor.price.Regular P := (bridge h).2.2

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.Prefull
