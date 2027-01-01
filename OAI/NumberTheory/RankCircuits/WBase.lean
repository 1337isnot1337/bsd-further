/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.W.GhostWindow
public import OAI.Algebra.Order.MultiplicationBounds

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- uniform complete ultrametric -/
class WBase (A : Type*) [NormedCommRing A] : Prop
    extends CompleteSpace A, IsUltrametricDist A where
  one_le : ‖(1 : A)‖ ≤ 1
  norm_pow (x : A) (n : ℕ) (hn : n ≠ 0) : ‖x ^ n‖ = ‖x‖ ^ n

instance (p : Nat.Primes) : WBase (Cp p) where
  one_le := norm_one.le
  norm_pow _ _ _ := _root_.norm_pow _ _

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Coil
open OAI.NumberTheory.RankCircuits

variable {A : Type*} [NormedCommRing A] [WBase A]

lemma layers_deep : Layers (Height (A:=A)) where
  zero _ := by simp [Height,(Real.exp_pos _).le]
  one := by simpa [Height] using (WBase.one_le (A:=A))
  add hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg hx := by simpa [Height]
  mul hx hy := by
    rw [Height, neg_add, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

end OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

namespace OAI.NumberTheory.RankCircuits
namespace W

open OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

variable (p : Nat.Primes) {A : Type*} [NormedCommRing A] [NormedAlgebra (Cp p) A] [WBase A]

/-- Restriction to each window preserves the pointwise ring operations.
At height zero the unilateral product has height zero again. -/
def finiteRing (n : ℕ) : Subring (ℤ → A) where
  carrier := {x | ∀ j, Prec p Height n 0 (window j x)}
  zero_mem' := fun _ => (layers_deep.prec p n).zero 0
  one_mem' := fun _ => (layers_deep.prec p n).one
  add_mem' := fun hx hy j => (layers_deep.prec p n).add (hx j) (hy j)
  neg_mem' := fun hx j => (layers_deep.prec p n).neg (hx j)
  mul_mem' := by
    intro x y hx hy j
    have product := (layers_deep.prec p n).mul (hx j) (hy j)
    rw [add_zero] at product
    exact product

lemma mem_finiteRing {n : ℕ} {x : ℤ → A} :
    x ∈ finiteRing p n ↔ Valid p n x :=
  (valid_iff_windows p).symm

variable (A) in
private def sub : Subring (ℤ → A) := ⨅ n, finiteRing p n

private lemma mem_sub {x : ℤ → A} :
    x ∈ sub p A ↔ ∀ n, Valid p n x := by
  simp [sub, Subring.mem_iInf, mem_finiteRing]

end W

/-- Bilateral ghost ring -/
def W (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A] := ↥(W.sub p A)

abbrev Ainf (p : Nat.Primes) := W p (Cp p)

namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

@[no_expose] instance : CommRing (W p A) := inferInstanceAs (CommRing ↥(sub p A))

def seq : W p A →+* (ℤ → A) := (sub p A).subtype

def ghost (i : ℤ) : W p A →+* A := (Pi.evalRingHom _ i).comp seq

lemma ghost_eq (i : ℤ) (x : W p A) : ghost i x = seq x i := by rfl

@[ext] lemma ext {x y : W p A} (h : ∀ i, ghost i x = ghost i y) : x = y :=
  Subtype.ext (funext h)

lemma valid (x : W p A) (n : ℕ) : Valid p n (seq x) :=
  (mem_sub p).mp x.property n


lemma norm_ghost_le (i : ℤ) (x : W p A) : ‖ghost i x‖ ≤ 1 :=
  valid x 1 0 Nat.zero_lt_one i

def mk (x : ℤ → A) (h : ∀ n, Valid p n x) : W p A :=
  ⟨x, (mem_sub p).mpr h⟩

@[simp] lemma seq_mk (x : ℤ → A) (h : ∀ n, Valid p n x) :
    seq (mk x h) = x := by rfl

@[simp] lemma ghost_mk (x : ℤ → A) (h : ∀ n, Valid p n x) (i : ℤ) :
    ghost i (mk x h) = x i := by rfl

def phi (i : ℤ) : W p A ≃+* W p A where
  toFun x := mk (shift i (seq x)) fun n => (valid x n).shift p i
  invFun x := mk (shift (-i) (seq x)) fun n => (valid x n).shift p _
  left_inv x := ext fun j => congrArg (seq x) (show j + -i + i = j by simp)
  right_inv x := ext fun j => congrArg (seq x) (show j + i + -i = j by simp)
  map_add' _ _ := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

@[simp] lemma ghost_phi (i j : ℤ) (x : W p A) :
    ghost j (phi i x) = ghost (j + i) x := by rfl

def D (x : W p A) : W p A :=
  mk (delta p (seq x)) fun n =>
    ((valid_succ p).mp (valid x (n+1))).2

lemma seq_D (x : W p A) : seq (D x) = delta p (seq x) := by rfl


lemma seq_inj : Function.Injective (seq (p := p) (A := A)) :=
  Subtype.val_injective

lemma seq_phi (i : ℤ) (x : W p A) : seq (phi i x) = shift i (seq x) := by rfl

lemma D_spec (x : W p A) :
    (p.val : W p A) * D x = x - phi (-1) x ^ p.val := by
  apply seq_inj
  simpa only [map_mul, map_natCast, seq_D, map_sub, map_pow, seq_phi]
    using delta_spec p (seq x)

/-- A single Teichmüller digit. -/
@[expose] def IsTeich (x : W p A) : Prop := D x = 0

/-- Through the first k digits, depth is at least h. -/
@[expose] def Deep (k : ℕ) (h : ℝ) (x : W p A) : Prop :=
  ∀ m, m < k → ∀ j : ℤ, (p.val : ℝ)^j * h ≤ Real.log p.val →
    ‖ghost j (D^[m] x)‖ ≤ Real.exp (-((p.val : ℝ)^j * h))

/-- Lift the maps `f ∘ g j` to `W p A`. The differential identity lets us
bound the i-th iterate of `delta p` by applying `bound` to `d^[i] x`. -/
private def liftGhost {R B : Type*} [CommRing R] [CommRing B]
    (f : B →+* A) (g : ℤ → R →+* B) (d : R → R)
    (bound : ∀ x j, ‖f (g j x)‖ ≤ 1)
    (spec : ∀ x j, (p.val : B) * g j (d x) = g j x - g (j + -1) x ^ p.val) :
    R →+* W p A := by
  let G : R →+* (ℤ → A) := RingHom.pi fun j => f.comp (g j)
  have comm : Function.Semiconj G d (delta p) := by
    intro x
    apply (p_unit_alg p _).mul_right_inj.mp
    rw [delta_spec]
    ext j
    simpa [G, shift] using congrArg f (spec x j)
  refine G.codRestrict (sub p A) fun x => (mem_sub p).mpr ?_
  intro n i _ j
  rw [← comm.iterate_right i]
  exact bound (d^[i] x) j

private lemma ghost_D_spec (x : Ainf p) (j : ℤ) :
    (p.val : Cp p) * ghost j (D x) = ghost j x - ghost (j + -1) x ^ p.val := by
  simpa using congrArg (ghost j) (D_spec x)

section
variable {α : Type*} (f : (α → Cp p) →+* A)
    (hf : ∀ g : α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1)

/-- Apply `f` to each ghost coordinate of an `Ainf p`-valued family.
In particular, this maps indicators into `W p A` via `A`. -/
def eval
    (hf : ∀ g : α → Cp p, (∀ a, ‖g a‖ ≤ 1) → ‖f g‖ ≤ 1) :
    (α → Ainf p) →+* W p A :=
  liftGhost f (fun j => (ghost j).compLeft α) (fun x a => D (x a))
    (fun x j => hf _ fun a => norm_ghost_le j (x a)) (by
      intro x j
      ext a
      exact ghost_D_spec (x a) j)

@[simp] lemma ghost_eval (x : α → Ainf p) (j : ℤ) :
    ghost j (eval f hf x) = f (fun a => ghost j (x a)) := by rfl

variable (A) in
def scalar : Ainf p →+* W p A :=
  liftGhost (algebraMap (Cp p) A) ghost D (by
    intro x j
    rw [Algebra.algebraMap_eq_smul_one]
    exact (norm_smul_le _ _).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right
      (norm_ghost_le j x) (norm_nonneg _) WBase.one_le)) ghost_D_spec

@[simp] lemma ghost_scalar (x : Ainf p) (j : ℤ) :
    ghost j (scalar A x) = algebraMap (Cp p) A (ghost j x) := by rfl

lemma scalar_self (x : Ainf p) : scalar (Cp p) x = x := by ext; simp

end

lemma Teich_exists_of_seq (x : ℤ → A) (h : ∀ j, x (j+1) = x j ^ p.val)
    (h₀ : ‖x 0‖ ≤ 1) : ∃ y : W p A, IsTeich y ∧ seq y = x := by
  have d : delta p x = 0 := by
    funext j
    have hj : x j = x (j + -1) ^ p.val := by simpa using h (j + -1)
    simp [delta, shift, hj]
  -- Taking the p-th power preserves and reflects membership in the closed unit ball.
  have periodic : Function.Periodic (fun j => ‖x j‖ ≤ 1) 1 := by
    intro j
    change (‖x (j + 1)‖ ≤ 1) = (‖x j‖ ≤ 1)
    rw [h, WBase.norm_pow _ _ p.property.ne_zero]
    exact propext (pow_le_one_iff_of_nonneg (norm_nonneg _) p.property.ne_zero)
  have v (n) : Valid p n x := by
    rintro (_ | i) _ j
    · simpa using (periodic.int_mul_eq j).mpr h₀
    -- Every positive iterate vanishes since delta fixes zero.
    · rw [Function.iterate_succ_apply, d, Function.iterate_fixed (delta_zero p)]
      simp
  exact ⟨mk x v, seq_inj (by simpa [seq_D] using d), seq_mk _ _⟩


lemma teich_exists (x : Cp p) (h : ‖x‖ ≤ 1) :
    ∃ y : Ainf p, IsTeich y ∧ ghost 0 y = x := by
  choose root hroot using (fun z : Cp p => IsAlgClosed.exists_pow_nat_eq z p.property.pos)
  -- Start at x and take powers to the right and chosen roots to the left.
  let a (i : ℤ) := Int.inductionOn' (motive := fun _ => Cp p) i 0 x
    (fun _ _ z => z ^ p.val) (fun _ _ => root)
  have start : a 0 = x := Int.inductionOn'_self
  have step (i : ℤ) : a (i + 1) = a i ^ p.val := by
    rcases le_or_gt 0 i with hi | hi
    · exact Int.inductionOn'_add_one hi
    · have prev : a (i + 1 - 1) = root (a (i + 1)) :=
        Int.inductionOn'_sub_one (Int.add_one_le_of_lt hi)
      rw [add_sub_cancel_right] at prev
      rw [prev, hroot]
  obtain ⟨y, hy, seq_y⟩ := Teich_exists_of_seq a step (start.symm ▸ h)
  exact ⟨y, hy, (congrFun seq_y 0).trans start⟩

variable (p)

def pflat : Ainf p :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose

lemma pflat_spec : IsTeich (pflat p) ∧ ghost 0 (pflat p) = (p.val : Cp p) :=
  (teich_exists _ (IsUltrametricDist.norm_natCast_le_one (Cp p) p.val)).choose_spec

/-- generator at station zero -/
@[expose] def xi : Ainf p := (p.val : Ainf p) - pflat p

end W

end OAI.NumberTheory.RankCircuits
