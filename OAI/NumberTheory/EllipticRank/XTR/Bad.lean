/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Vanishing says complementary. -/
@[legal_def 3] def apart (a a' : V.Sub) :=
  (a ⊓ a').dim + (V.dim - (a ⊔ a').dim)

/-- Vanishing says both pairs complementary; a splits along b;
and a ∧ b ≤ c. -/
@[legal_def 3] def bad (a a' b b' c : V.Sub) :=
  apart a a' + apart b b' + (V.dim - (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)).dim)

end OAI.NumberTheory.RankCircuits.XTR
