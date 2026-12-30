/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Iterated choice of scales (and size index innermost) for common restriction. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Find

open Filter

/-- Choose the first `l` scales in order, leaving later entries at zero.
Axis zero is outermost. Keeping the final index type makes each choice
an update of the same scale vector used by the greedy plan. -/
noncomputable def axisUF (D : ℕ) : (l : ℕ) → l ≤ D → Ultrafilter (Fin D → ℕ)
  | 0, _ => pure (fun _ => 0)
  | l + 1, h => (axisUF D l (Nat.le_of_succ_le h)).bind fun j =>
      (hyperfilter ℕ).map fun u => Function.update j ⟨l, h⟩ u

variable {D : ℕ}

/-- Axis scales chosen first; size index sent to infinity inside, at *fixed* scales. -/
noncomputable def findUF (D : ℕ) : Ultrafilter ((Fin D → ℕ) × ℕ) :=
  (axisUF D D le_rfl).bind fun j => (hyperfilter ℕ).map (Prod.mk j)

variable {p : (Fin D → ℕ) × ℕ → Prop}

lemma eventually_findUF :
    (∀ᶠ x in (findUF D).toFilter, p x) ↔ ∀ᶠ j in axisUF D D le_rfl, ∀ᶠ n in hyperfilter ℕ, p (j, n) :=
  Iff.rfl

lemma eventually_findUF_of_forall (h : ∀ j, ∀ᶠ n in atTop, p (j, n)) :
    ∀ᶠ x in (findUF D).toFilter, p x :=
  eventually_findUF.mpr (Eventually.of_forall fun j => (h j).filter_mono Nat.hyperfilter_le_atTop)

lemma tendsto_snd_findUF_hyper :
    Tendsto Prod.snd (findUF D).toFilter (hyperfilter ℕ) := by
  intro s hs
  exact eventually_findUF.mpr (Eventually.of_forall fun _ => hs)

lemma tendsto_snd_findUF : Tendsto Prod.snd (findUF D).toFilter atTop :=
  tendsto_snd_findUF_hyper.mono_right Nat.hyperfilter_le_atTop

end OAI.NumberTheory.BSD.RADCOM.Find
