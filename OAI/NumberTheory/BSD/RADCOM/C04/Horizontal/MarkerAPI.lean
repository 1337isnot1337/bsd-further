/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.CoreProof
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs

/-!
# Horizontal pencil, pullbacks and deck translations

The condition for pulling a marker back. The laws are proved in `MarkerProof`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet CategoryTheory AG.Space

/-- Conditions on a pullback. -/
structure CanPull (A : HMat ℕ) (P : QMat ℕ ℕ) : Prop where
  integral : P.Integral True color color
  pd : ∃ s t, A.PD s ∧ (A.pull P).PD t ∧ s.card = t.card

end OAI.NumberTheory.BSD.RADCOM.Coh
