/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Pack
public import OAI.NumberTheory.RankCircuits.Trop.SignTransport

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

/-- Test the sign violation against the magnitude of the target. For a
nonnegative conclusion the violation is `-x`. At target zero these tests
require the exact sign in signed mode and exact vanishing otherwise. -/
theorem tests {minus : Bool} :
    Cone k signed t minus x ↔
      ∀ c : k.K, (signed = true → 0 ≤ c) → c ≼ 1 → c * (cond minus x (-x)) ≤ |t| := by
  cases signed
  · have test := small_tests (g := 2) (x := cond minus x (-x)) (y := |t|)
    cases minus
    all_goals simpa [Cone, Good, Much, Grow, abs_nonneg] using test
  · have test := signed_tests (g := 2) (x := cond minus x (-x)) (y := |t|)
    cases minus
    all_goals simpa [Cone, Good, Much, Grow, abs_nonneg] using test

theorem add (hx : Cone k signed t false x) (hy : Cone k signed t false y) :
    Cone k signed t false (x + y) := by
  apply (tests k).mpr
  intro c sign bound
  -- Give each summand half the target by doubling its test scalar.
  have sign' : signed = true → 0 ≤ 2 * c := fun h => mul_nonneg zero_le_two (sign h)
  have bound' : 2 * c ≼ 1 := by
    rw [two_mul]
    exact bound.add bound
  have left := (tests k).mp hx (2 * c) sign' bound'
  have right := (tests k).mp hy (2 * c) sign' bound'
  apply (mul_le_mul_iff_right₀ zero_lt_two).mp
  change 2 * (c * -(x + y)) ≤ 2 * |t|
  rw [← mul_assoc, neg_add, mul_add, two_mul |t|]
  exact add_le_add left right

end Cone
end X.D

end OAI.NumberTheory.RankCircuits.Tropic
