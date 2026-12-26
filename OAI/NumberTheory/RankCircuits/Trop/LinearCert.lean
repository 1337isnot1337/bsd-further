/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Pack

/-!
The solver tracks signs relative to a chosen scale. Adding a term small
compared with that scale to a nonnegative term gives a sum that is either
nonnegative or itself small compared with the scale.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)

/-- In signed mode: x has indicated sign (false = nonnegative). Else x vanishes. -/
def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (g x y : k.K) : Prop := x ≼ₐ[g] y

/-- Atom used in linear case splits (signed case). -/
def Promo (minus : Bool) (t x : k.K) : Prop := (t ≼ x) ∧ ¬ Good k true minus x

namespace X.D

/-- A prescribed sign or zero, modulo terms small compared with `t`. -/
def Cone (signed : Bool) (t : k.K) (minus : Bool) (x : k.K) : Prop :=
  Good k signed minus x ∨ x ≺ t

namespace Cone

variable {signed : Bool} {t x y : k.K}

theorem add (hx : Cone k signed t false x) (hy : Cone k signed t false y) :
    Cone k signed t false (x + y) := by
  refine add_of_dominant (Cone k signed t false) hx hy ?_
  intro a b hab hb
  have bound : a + b ≼ b := Grow.add_of_abs_le hab
  rcases hb with good | small
  · left
    cases signed with
    | false =>
      change b = 0 at good
      subst b
      exact bound.eq_zero
    | true =>
      change 0 ≤ b at good
      rw [abs_of_nonneg good] at hab
      exact neg_le_iff_add_nonneg'.mp ((neg_le_abs a).trans hab)
  · exact Or.inr (bound.trans_much small)

end Cone
end X.D

end OAI.NumberTheory.RankCircuits.Tropic
