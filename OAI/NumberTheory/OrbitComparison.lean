/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Comparing two orbits

A one-step comparison propagates if the two maps can be interchanged in the
required direction on the first orbit. The relation need not be reflexive.
-/

public section

namespace OAI.NumberTheory

/-- Compare iterates starting at opposite ends of a bound on `x`.
Only the forward `F`-orbit of `x` needs the interchange inequality. -/
theorem orbit_compare {X : Type*} (R : X → X → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    {F G : X → X} {l x u : X} (lo : R l x) (hi : R x u)
    (left : ∀ {a b}, R a b → R (F a) (F b))
    (right : ∀ {a b}, R a b → R (G a) (G b))
    (swap : ∀ i : ℕ, R (F (G (F^[i] x))) (G (F (F^[i] x))))
    (step : R (F x) (G x)) (k : ℕ) : R (F^[k] l) (G^[k] u) := by
  have along (i : ℕ) : R (F (F^[i] x)) (G (F^[i] x)) := by
    induction i with
    | zero => exact step
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact trans (left ih) (swap i)
  -- Start the comparison at the upper bound. This also covers zero steps.
  have upper : R (F^[k] x) (G^[k] u) := by
    induction k with
    | zero => exact hi
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact trans (along i) (right ih)
  have lower (m : ℕ) : R (F^[m] l) (F^[m] x) := by
    induction m with
    | zero => exact lo
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact left ih
  exact trans (lower k) upper

/-- An additive map acts by repeated translation along the orbit of `x`
if it translates `x` by `v` and fixes `v`, both up to the relation. -/
theorem orbit_compare_add {X : Type*} [AddCommMonoid X] {H : Type*} [FunLike H X X]
    [AddHomClass H X X] (R : X → X → Prop)
    (refl : ∀ a, R a a) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (translate : ∀ {a b}, R a b → ∀ c, R (a + c) (b + c))
    (F : H) (preserve : ∀ {a b}, R a b → R (F a) (F b))
    {x v : X} (fixed : R (F v) v) (step : R (F x) (x + v)) (k : ℕ) :
    R (F^[k] x) (x + k • v) := by
  have swap (y : X) : R (F (y + v)) (F y + v) := by
    rw [map_add, add_comm (F y) (F v), add_comm (F y) v]
    exact translate fixed (F y)
  rw [← add_right_iterate_apply]
  exact orbit_compare R trans (F := F) (G := (· + v)) (refl x) (refl x)
    preserve (fun h => translate h v) (fun i => swap (F^[i] x)) step k

/-- A stride identity under an arbitrary observation is equivalent to its
one-step tests weighted by powers of the correction factor. -/
theorem power_tests_iff {R M : Type*} [Monoid R]
    (τ : R → M) (r : R) (d : ℕ) (D : ℕ → R) :
    (∀ j n : ℕ, τ (r ^ j * D (n + d)) = τ (r ^ (j + 1) * D n)) ↔
    (∀ k n : ℕ, τ (D (n + d * k)) = τ (r ^ k * D n)) := by
  constructor
  · intro tests k n
    let shift (A : ℕ → R) (i : ℕ) := A (i + d)
    let weight (A : ℕ → R) (i : ℕ) := r * A i
    let agree (A B : ℕ → R) := ∀ j i : ℕ, τ (r ^ j * A i) = τ (r ^ j * B i)
    have preserve {A B} (h : agree A B) : agree (weight A) (weight B) := by
      intro j i
      simpa only [weight, pow_succ, mul_assoc] using h (j + 1) i
    have step : agree (shift D) (weight D) := by
      intro j i
      simpa only [shift, weight, pow_succ, mul_assoc] using tests j i
    have compared : agree (shift^[k] D) (weight^[k] D) :=
      orbit_compare agree (fun h g j i => (h j i).trans (g j i))
        (F := shift) (G := weight) (l := D) (x := D) (u := D)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun h j i => h j (i + d)) preserve
        (fun _ _ _ => rfl) step k
    have shifted (m i : ℕ) : shift^[m] D i = D (i + d * m) := by
      induction m generalizing i with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change shift^[k] D (i + d) = _
        rw [ih, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
    have eval : Function.Semiconj (fun A : ℕ → R => A n) weight (r * ·) := fun _ => rfl
    have weighted : weight^[k] D n = r ^ k * D n :=
      (eval.iterate_right k D).trans (mul_left_iterate_apply r (D n))
    simpa only [pow_zero, one_mul, shifted, weighted] using compared 0 n
  · intro strides j n
    -- The two strides end at the same index.
    rw [← strides j (n + d), ← strides (j + 1) n, Nat.mul_succ,
      Nat.add_right_comm, Nat.add_assoc]

end OAI.NumberTheory
