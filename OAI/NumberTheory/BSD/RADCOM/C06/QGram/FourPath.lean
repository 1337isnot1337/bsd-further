/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Four-letter Plucker identity

Carry a letter `u` along a path past four others. For two symmetric Plucker symbols, the
result is an alternating sum of three-letter paths, plus terms that pair two of the four.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
namespace FourPath
variable {A B R : Type*} [CommRing R]

/-- A path from `x` to `y` through three letters. -/
def word (p : A → A → R) (q : B → B → R) (x : A) (y : B) (a b c : A × B) : R :=
  p x a.1 * q a.2 b.2 * p b.1 c.1 * q c.2 y

/-- The pairing of two letters. -/
def pair (p : A → A → R) (q : B → B → R) (a b : A × B) : R := p a.1 b.1 * q a.2 b.2

/-- What is left after carrying `u` past `e0 e1 e2 e3` and reversing the four letters. -/
def total (p : A → A → R) (q : B → B → R) (x : A) (y : B) (u e0 e1 e2 e3 : A × B) : R :=
  let w := word p q x y
  let t := pair p q
  (q e3.2 e0.2 * p e0.1 e1.1 * q e1.2 e2.2 * p e2.1 e3.1 -
      p e3.1 e0.1 * q e0.2 e1.2 * p e1.1 e2.1 * q e2.2 e3.2) * (p x u.1 * q u.2 y) +
    2 * (-(t u e0 * w e1 e2 e3) + t u e1 * w e0 e2 e3 - t u e2 * w e0 e1 e3 + t u e3 * w e0 e1 e2) +
    (t e0 e1 * (w u e2 e3 - w e2 e3 u) -
      t e0 e2 * (w u e1 e3 - w e1 e3 u) +
      t e0 e3 * (w u e1 e2 - w e1 e2 u) -
      t e1 e2 * (w u e3 e0 - w e3 e0 u) +
      t e1 e3 * (w u e2 e0 - w e2 e0 u) -
      t e2 e3 * (w u e1 e0 - w e1 e0 u))

variable {M : Type*} [AddCommGroup M] [Module R M]

def PluckerAt (m : M) (p : A → A → R) : Prop :=
  ∀ x y z w, (p x y * p z w + p x z * p y w + p x w * p y z) • m = 0

/-- The four-letter identity on one vector. Each Plucker relation annihilates `m`,
so any linear combination of them does too. Group terms with the same relation. -/
theorem PluckerAt.total {m : M} {p : A → A → R} {q : B → B → R}
    (hp : PluckerAt m p) (hq : PluckerAt m q)
    (hsp : ∀ a b, p a b = p b a) (hsq : ∀ a b, q a b = q b a) (x : A) (y : B)
    (u e0 e1 e2 e3 : A × B) : FourPath.total p q x y u e0 e1 e2 e3 • m = 0 := by
  simp only [FourPath.total, word, pair, hsp e0.1 u.1, hsp e2.1 u.1, hsp e3.1 u.1,
    hsp e1.1 e0.1, hsp e2.1 e0.1, hsp e3.1 e0.1, hsq e1.2 e0.2, hsq e2.2 e0.2, hsq e3.2 e0.2]
  linear_combination (norm := module)
    -- Relations for p.
    (-2 * p e2.1 e3.1 * q e1.2 e2.2 * q e3.2 y * q u.2 e0.2) • hp x u.1 e0.1 e1.1 +
    (-p e1.1 e2.1 * q e0.2 e1.2 * q e2.2 e3.2 * q u.2 y) • hp x u.1 e0.1 e3.1 +
    (-p u.1 e3.1 * q e0.2 e1.2 * q e2.2 e3.2 * q u.2 y) • hp x e0.1 e1.1 e2.1 +
    (p u.1 e0.1 * q u.2 y * (q e0.2 e3.2 * q e1.2 e2.2 + q e0.2 e1.2 * q e2.2 e3.2)) •
      hp x e1.1 e2.1 e3.1 +
    (-p x e1.1 * q e0.2 e3.2 * q e1.2 e2.2 * q u.2 y) • hp u.1 e0.1 e2.1 e3.1 +
    (-2 * p x e0.1 * q e0.2 e1.2 * q e3.2 y * q u.2 e2.2) • hp u.1 e1.1 e2.1 e3.1 +
    (p x u.1 * (q e0.2 y * q e1.2 e3.2 * q u.2 e2.2 - q e0.2 e2.2 * q e3.2 y * q u.2 e1.2)) •
      hp e0.1 e1.1 e2.1 e3.1 +
    -- Relations for q.
    (p e2.1 e3.1 * q e3.2 y * (2 * p u.1 e1.1 * p x e0.1 + p e0.1 e1.1 * p x u.1)) •
      hq u.2 e0.2 e1.2 e2.2 +
    (p e0.1 e1.1 * p e2.1 e3.1 * p x u.1 * q e1.2 e2.2) • hq u.2 e0.2 e3.2 y +
    (-p x u.1 * q e0.2 y * (p e0.1 e3.1 * p e1.1 e2.1 + p e0.1 e1.1 * p e2.1 e3.1)) •
      hq u.2 e1.2 e2.2 e3.2 +
    (2 * p e1.1 e2.1 * p u.1 e3.1 * p x e0.1 * q e0.2 e1.2) • hq u.2 e2.2 e3.2 y +
    (q u.2 y * (p x e1.1 * p e0.1 e2.1 * p u.1 e3.1 - p x e2.1 * p e1.1 e3.1 * p u.1 e0.1)) •
      hq e0.2 e1.2 e2.2 e3.2 +
    (p e0.1 e3.1 * p e1.1 e2.1 * p x u.1 * q u.2 e1.2) • hq e0.2 e2.2 e3.2 y

end FourPath
end OAI.NumberTheory.BSD.RADCOM.Eul
