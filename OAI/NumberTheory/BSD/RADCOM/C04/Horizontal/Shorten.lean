/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid
public import OAI.NumberTheory.BSD.RADCOM.RatReal

/-!
# Unary shortening and signed translations

The shortening relation needed for diagonal pair geometry. The packets satisfy it by
`ShortenProof`, from horizontal wall systems.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

/-- Packet shortening: embed smaller system into larger system as
one packet, with packet preimages given by the depth shift. -/
structure Sheet.Shortens {C : Sheet} {Λ : Type*} (X Y : C.Ob)
    (P Q : Λ → ℝ → C.Cut) (g : Λ) (r : ℝ) (f : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  mono : f.Mono
  im : f.im = Q g r
  same (b) : f.comap (Q g b) = P g (b-r)
  other {g'} : g' ≠ g → ∀ b, f.comap (Q g' b) = P g' b

end OAI.NumberTheory.BSD.RADCOM
