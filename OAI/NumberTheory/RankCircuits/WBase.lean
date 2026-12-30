/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Place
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

namespace W

variable (p : Nat.Primes)
variable {A : Type*} [NormedCommRing A]

/-- shift on ghost sequences -/
@[expose] def shift (i : ℤ) : (ℤ → A) →+* (ℤ → A) where
  toFun x j := x (j + i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [NormedAlgebra (Cp p) A]

/-- arithmetic differential on nonprojected ghost sequences -/
@[expose] def delta (x : ℤ → A) : ℤ → A :=
  (p.val : Cp p)⁻¹ • (x - shift (-1) x ^ p.val)


lemma p_unit : IsUnit (p.val : Cp p) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)

lemma p_unit_alg (R : Type*) [CommRing R] [Algebra (Cp p) R] :
    IsUnit (p.val : R) := by
  simpa using (p_unit p).map (algebraMap (Cp p) R)

lemma delta_spec (x : ℤ → A) :
    (p.val : ℤ → A) * delta p x = x - shift (-1) x ^ p.val := by
  rw [delta, ← map_natCast (algebraMap (Cp p) (ℤ → A)), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (p_unit p).ne_zero, one_smul]

lemma delta_shift (i : ℤ) (x : ℤ → A) :
    delta p (shift i x) = shift i (delta p x) := by
  ext j
  simp [delta, shift, add_right_comm j i]

lemma delta_zero : delta p (0 : ℤ → A) = 0 := by
  simp [delta, p.property.ne_zero]

lemma delta_one : delta p (1 : ℤ → A) = 0 := by simp [delta]

lemma delta_add (x y : ℤ → A) :
    delta p (x + y) = delta p x + delta p y -
      shift (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : ℤ → A)) := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_sub, mul_add, delta_spec, delta_spec,
    ← map_pow, add_pow_prime_eq' p.property]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring


lemma delta_mul (x y : ℤ → A) :
    delta p (x * y) = delta p x * y + shift (-1) x ^ p.val * delta p y := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_add, ← mul_assoc, delta_spec,
    mul_left_comm (p.val : ℤ → A) _ (delta p y), delta_spec, map_mul, mul_pow]
  ring

/-- compatible to depth n -/
@[expose] def Valid (n : ℕ) (x : ℤ → A) : Prop :=
  ∀ i, i < n → ∀ j, ‖(delta p)^[i] x j‖ ≤ 1

lemma Valid.shift (i : ℤ) {n : ℕ} {x : ℤ → A} (h : Valid p n x) :
    Valid p n (shift i x) := by
  have comm : Function.Commute (delta p) (W.shift (A := A) i) := delta_shift p i
  intro k hk j
  rw [comm.iterate_left k]
  exact h k hk (j + i)


lemma valid_succ {n : ℕ} {x : ℤ → A} :
    Valid p (n + 1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ Valid p n (delta p x) := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)

private lemma Valid.of_succ {n : ℕ} {x : ℤ → A} (h : Valid p (n + 1) x) :
    Valid p n x :=
  fun i hi => h i (Nat.lt_succ_of_lt hi)

variable [WBase A]

/-- Construct the subring of valid sequences together with its membership test.
At depth n + 1 the correction in the addition law lies in the depth n subring. -/
private def finiteRingAux (n : ℕ) :
    {S : Subring (ℤ → A) // ∀ {x}, x ∈ S ↔ Valid p n x} := by
  induction n with
  | zero => exact ⟨⊤, by simp [Valid]⟩
  | succ n ih =>
    obtain ⟨S, e⟩ := ih
    have step {x : ℤ → A} : Valid p (n+1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ delta p x ∈ S :=
      (valid_succ p).trans (and_congr_right' e.symm)
    have old {x : ℤ → A} (h : Valid p (n+1) x) : x ∈ S :=
      e.mpr (h.of_succ p)
    have shifted {x : ℤ → A} (h : x ∈ S) : shift (-1) x ∈ S :=
      e.mpr ((e.mp h).shift p (-1))
    have delta_sum {x y : ℤ → A} (hx : x ∈ S) (hy : y ∈ S) :
        delta p (x+y) ∈ S ↔ delta p x + delta p y ∈ S := by
      rw [delta_add, sub_eq_add_neg]
      apply add_mem_cancel_right
      apply S.neg_mem
      apply shifted
      exact S.sum_mem fun _ _ =>
        S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)
    exact ⟨{
      carrier := {x | Valid p (n+1) x}
      zero_mem' := step.mpr (by simp [delta_zero])
      one_mem' := step.mpr ⟨fun _ => WBase.one_le, by simp [delta_one]⟩
      add_mem' := fun {x y} hx hy => step.mpr
        ⟨fun j => (IsUltrametricDist.norm_add_le_max (x j) (y j)).trans
          (max_le ((step.mp hx).1 _) ((step.mp hy).1 _)),
        (delta_sum (old hx) (old hy)).mpr (S.add_mem (step.mp hx).2 (step.mp hy).2)⟩
      mul_mem' := fun {x y} hx hy => step.mpr
        ⟨fun j => (norm_mul_le (x j) (y j)).trans
          (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right
            ((step.mp hx).1 _) (norm_nonneg _) ((step.mp hy).1 _)), by
          rw [delta_mul]
          exact S.add_mem (S.mul_mem (step.mp hx).2 (old hy))
            (S.mul_mem (S.pow_mem (shifted (old hx)) _) (step.mp hy).2)⟩
      neg_mem' := fun {x} hx => by
        refine step.mpr ⟨fun j => by simpa using (step.mp hx).1 j, ?_⟩
        -- Apply the sum test to x + (-x) and cancel delta x.
        apply (add_mem_cancel_left (step.mp hx).2).mp
        apply (delta_sum (old hx) (S.neg_mem (old hx))).mp
        simp [delta_zero]
    }, Iff.rfl⟩

def finiteRing (n : ℕ) : Subring (ℤ → A) :=
  (finiteRingAux p n).val

lemma mem_finiteRing {n : ℕ} {x : ℤ → A} :
    x ∈ finiteRing p n ↔ Valid p n x :=
  (finiteRingAux p n).property

variable (A) in
private def sub : Subring (ℤ → A) := ⨅ n, finiteRing p n

private lemma mem_sub {x : ℤ → A} :
    x ∈ sub p A ↔ ∀ n, Valid p n x := by
  simp [sub, Subring.mem_iInf, mem_finiteRing]

end W

/-- Bilateral ghost ring -/
def W (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A] := ↥(W.sub p A)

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
  left_inv x := ext fun j => by
    change seq x (j + -i + i) = seq x j
    simp
  right_inv x := ext fun j => by
    change seq x (j + i + -i) = seq x j
    simp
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

end W

abbrev Ainf (p : Nat.Primes) := W p (Cp p)


namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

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

end W


namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

lemma Teich_exists_of_seq (x : ℤ → A) (h : ∀ j, x (j+1) = x j ^ p.val)
    (h₀ : ‖x 0‖ ≤ 1) : ∃ y : W p A, IsTeich y ∧ seq y = x := by
  have hx : x = shift (-1) x ^ p.val := by
    ext j
    simpa [shift] using h (j + -1)
  have d : delta p x = 0 := by
    rw [delta, sub_eq_zero.mpr hx, smul_zero]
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
