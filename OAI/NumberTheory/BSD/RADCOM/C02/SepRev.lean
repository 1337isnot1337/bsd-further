/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.RevStage
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMetric

/-!
# Reversing metric separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G

def dualMixer {k D : ℕ} [NeZero k] [NeZero D] (g : Mixer k D) : Mixer k D :=
  ((slots k).prod (slots D)).dual g

def Request.dual (r : Request) : Request := {
  r with
  tests := fun i => { r.tests i with g := dualMixer (r.tests i).g }
}

theorem dual_mark (r : Request) : dualMixer r.w.diagonal = r.w.diagonal := by
  unfold dualMixer
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  rw [Slots.toMatrix'_dual]
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  change Permutations.phase _ * _ = Permutations.phase _ * _
  by_cases e : i = j
  · rw [e]
  · simp [e, Ne.symm e]

theorem StageSep.rev
    {P : Type} {ν : P → ℝ} {D₀ : ℕ → ℕ} {S : Stage ν} (h : StageSep D₀ S) (w : S.Windows)
    : StageSep D₀ (S.rev w) := by
  intro r hr
  obtain ⟨A, X, lo, hi, h0, hm⟩ := h r.dual hr
  refine ⟨A, revPt X, ?_, lo, h0, fun _ => hm.upper _, ?_⟩
  · change X ≤ shift 0 (- -20)
    simpa using hi
  · change _ ≤ displ X _ (dualMixer r.w.diagonal)
    rw [dual_mark]
    exact hm.lower

end OAI.NumberTheory.BSD.RADCOM.Sep
