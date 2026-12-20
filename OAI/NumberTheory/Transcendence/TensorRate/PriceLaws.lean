/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- The width argument uses ordinary product and restriction laws and
the normalization on shared labels. -/
structure LabelPrice (K S : Type) [Field K] where
  val : Obj K S → ℝ
  zero : val 0 = 0
  nonneg (x) : 0 ≤ val x
  mul {x y} : x ≠ 0 → y ≠ 0 → val (x * y) = val x + val y
  res {x y} : x.Res y → val y ≤ val x
  label_eq {I X : Type} [Finite I] [Nonempty I] [Finite X] [Nonempty X] (g : I → S) :
    val (Raw.label K g X).obj = val (Raw.label K g (Fin 2)).obj * bits X

namespace LabelPrice

variable {K S I J X : Type} [Field K]

instance : CoeFun (LabelPrice K S) (fun _ => Obj K S → ℝ) := ⟨val⟩

def ofPrice (p : Price K S) : LabelPrice K S where
  val := p
  zero := p.zero
  nonneg := p.nonneg
  mul := p.mul
  res := p.res
  label_eq g := p.label g

variable (p : LabelPrice K S)

attribute [simp] LabelPrice.zero

@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this

lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le

@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]

def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj

def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj

lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]

lemma width_mono [Finite I] [Finite J] {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)

lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _

lemma label [Finite I] [Nonempty I] [Finite X] [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := p.label_eq g

lemma edge [Finite X] [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl

end LabelPrice

/-- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : LabelPrice K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

end OAI.NumberTheory.Transcendence.TensorRate
