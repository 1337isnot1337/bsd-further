module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Four-point determinant

Use two species of modes. A subset of each species labels one external
point. The rows use the first species and the columns the second.
The two apices are at 1 and u⁴, and the two bases at ∞ and 0.
We specialize the determinant at u = 1, factor it near u = 0, and
exchange the apices to recover the expansion at infinity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Matrix Finset
open scoped Classical

variable {R : Type} [CommRing R] {N k d : ℕ}

private theorem pascalSum {x : R} (hx : x ^ N = 0) (k : ℕ) :
    (1 - x) ^ (k + 1) * (∑ n ∈ range N, ((k + n).choose k : R) * x ^ n) = 1 := by
  -- Evaluate the inverse series at x. All terms of degree at least N vanish.
  have hC : MvPowerSeries.constantCoeff (PowerSeries.C x) = x := PowerSeries.constantCoeff_C x
  have hsubst : PowerSeries.HasSubst (PowerSeries.C x) := by
    change IsNilpotent (MvPowerSeries.constantCoeff (PowerSeries.C x))
    rw [hC]
    exact ⟨N, hx⟩
  let eval : PowerSeries R →+* R :=
    PowerSeries.constantCoeff.comp (PowerSeries.substAlgHom (R := R) hsubst).toRingHom
  have eval_X : eval PowerSeries.X = x := by
    change PowerSeries.constantCoeff (PowerSeries.substAlgHom hsubst PowerSeries.X) = x
    rw [PowerSeries.substAlgHom_X, PowerSeries.constantCoeff_C]
  have eval_mk (c : ℕ → R) : eval (PowerSeries.mk c) = ∑ n ∈ range N, c n * x ^ n := by
    change MvPowerSeries.constantCoeff (PowerSeries.substAlgHom hsubst (PowerSeries.mk c)) = _
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst hsubst,
      PowerSeries.coeff_mk, map_pow, hC, smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro n hn
    refine mem_coe.mpr (mem_range.mpr (lt_of_not_ge fun hN => ?_))
    exact hn (by simp only [pow_eq_zero_of_le hN hx, mul_zero])
  have inverse := congrArg eval (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R k)
  rw [map_mul, map_pow, map_sub, map_one, eval_X, eval_mk] at inverse
  exact (mul_comm _ _).trans inverse

def C (i j : ℕ) : ℤ := (-1) ^ i * ((i + j).choose i : ℤ)
def P (n i : ℕ) : ℤ := n.choose i

/-- The cross-apex coupling after clearing the moving pole. The binomial series
turns the finite sum into the inverse of the required power of `1 - u⁴`. -/
private theorem pole {u : R} (hu : u ^ N = 0) (i j l : ℕ) :
    (1 - u ^ 4) ^ (i + j + 1) * (∑ n : Fin N, (C i n : R) * (u ^ (4 * n.val + l) * (P n j : R))) =
      (C i j : R) * u ^ (4 * j + l) := by
  let f (n : ℕ) := (C i n : R) * (u ^ (4 * n + l) * (P n j : R))
  have pre : ∑ n ∈ range j, f n = 0 :=
    sum_eq_zero fun n hn => by simp [f, P, Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  have post : ∑ n ∈ range j, f (N + n) = 0 :=
    sum_eq_zero fun n hn => by simp [f, pow_eq_zero_of_le (show N ≤ 4 * (N + n) + l by omega) hu]
  have e (n : ℕ) : f (j + n) = (C i j : R) * u ^ (4 * j + l) *
      (((i + j + n).choose (i + j) : R) * (u ^ 4) ^ n) := by
    have h' := Nat.choose_mul (n := i + j + n) (k := i + j) (s := i) (by omega)
    rw [show i + j + n - i = j + n by omega, show i + j - i = j by omega] at h'
    simp only [f, C, P, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      ← add_assoc, pow_add, pow_mul]
    have h'' : ((i + j + n).choose i : R) * ((j + n).choose j : R) =
        ((i + j + n).choose (i + j) : R) * ((i + j).choose i : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, h']
    linear_combination (-1 : R) ^ i * u ^ (4 * j) * u ^ l * (u ^ 4) ^ n * h''
  have hs := sum_range_add f N j
  rw [post, add_zero, add_comm, sum_range_add, pre, zero_add] at hs
  change _ * (∑ n : Fin N, f n.val) = _
  rw [Fin.sum_univ_eq_sum_range, ← hs]
  simp_rw [e]
  rw [← mul_sum, mul_left_comm, pascalSum (by rw [← pow_mul, mul_comm, pow_mul, hu]; simp :
    (u ^ 4) ^ N = 0), mul_one]

abbrev Half (k d : ℕ) := Fin k ⊕ Fin d
abbrev Slots (k d : ℕ) := Half k d ⊕ Half k d
abbrev Pair (k : ℕ) := (Fin k → ℕ) × (Fin k → ℕ)

inductive Site | A | X | B | Y
open Site

def site : Slots k d → Site :=
  Sum.elim (Sum.elim (fun _ => A) (fun _ => X)) (Sum.elim (fun _ => B) (fun _ => Y))

def mode (a b : Fin k → ℕ) (x y : Fin d → ℕ) : Slots k d → ℕ :=
  Sum.elim (Sum.elim a x) (Sum.elim b y)

def δ (i j : ℕ) : ℤ := if i = j then 1 else 0

/-- The four local blocks of the kernel. The power of 1-u⁴ assigned to an
apex row is i+1, and to an apex column j. The two cross-apex blocks
have already consumed both factors in clearing the pole. -/
def entry (u : R) (i j : ℕ) : Site → Site → R
  | A, B => C i j * u ^ (4 * j + 1)
  | B, A => -C j i * u ^ (4 * i + 3)
  | A, X => -P j i * (1 - u ^ 4) ^ (i + 1)
  | X, A => P i j * (1 - u ^ 4) ^ j
  | B, Y => C i j * (1 - u ^ 4) ^ (i + 1)
  | Y, B => -C j i * (1 - u ^ 4) ^ j
  | A, Y => C i j * (1 - u ^ 4) ^ (i + 1) * u ^ (4 * j + 1)
  | Y, A => -C j i * (1 - u ^ 4) ^ j * u ^ (4 * i + 3)
  | B, X => -P j i * (1 - u ^ 4) ^ (i + 1) * u ^ (4 * j + 3)
  | X, B => P i j * (1 - u ^ 4) ^ j * u ^ (4 * i + 1)
  | X, Y => δ i j * u ^ (4 * i + 1)
  | Y, X => -δ i j * u ^ (4 * i + 3)
  | _, _ => 0

def M (u : R) (a b : Pair k) (x y : Pair d) : Matrix (Slots k d) (Slots k d) R :=
  Matrix.of fun i j => entry u (mode a.1 b.1 x.1 y.1 i)
    (mode a.2 b.2 x.2 y.2 j) (site i) (site j)

abbrev Channel (N : ℕ) := Fin N ⊕ Fin N

def color : Channel N → Bool := Sum.elim (fun _ => true) (fun _ => false)
def index : Channel N → ℕ := Sum.elim (fun n => 2 * n.val) (fun n => 2 * n.val + 1)

def left (N : ℕ) (a : Pair k) (x : Pair d) : Port (Half k d) (Channel N) where
  core := Matrix.fromBlocks 0 (Matrix.of fun i j => -P (x.2 j) (a.1 i))
    (Matrix.of fun i j => P (x.1 i) (a.2 j)) 0
  emit := Matrix.of fun i n => Sum.elim (fun j => C (a.1 j) (n.elim Fin.val Fin.val))
    (fun j => δ (x.1 j) (n.elim Fin.val Fin.val)) i
  take := Matrix.of fun n i => Sum.elim (fun j => C (a.2 j) (n.elim Fin.val Fin.val))
    (fun j => δ (x.2 j) (n.elim Fin.val Fin.val)) i

def right (N : ℕ) (b : Pair k) (y : Pair d) : Port (Half k d) (Channel N) where
  core := Matrix.fromBlocks 0 (Matrix.of fun i j => C (b.1 i) (y.2 j))
    (Matrix.of fun i j => -C (b.2 j) (y.1 i)) 0
  emit := Matrix.of fun i n => -Sum.elim (fun j => P (n.elim Fin.val Fin.val) (b.1 j))
    (fun j => δ (y.1 j) (n.elim Fin.val Fin.val)) i
  take := Matrix.of fun n i => Sum.elim (fun j => P (n.elim Fin.val Fin.val) (b.2 j))
    (fun j => δ (y.2 j) (n.elim Fin.val Fin.val)) i

def exp (l : ℕ) (a b : Fin k → ℕ) : Slots k d → ℕ :=
  Sum.elim (Sum.elim (fun i => a i + l) (fun _ => 0))
    (Sum.elim (fun i => b i + l) (fun _ => 0))

private theorem contract {u : R} (hu : u ^ N = 0) (j l : ℕ) (f : ℕ → R) :
    (∑ n : Fin N, f n.val * (u ^ (4 * n.val + l) * (δ j n.val : R))) =
      f j * u ^ (4 * j + l) := by
  by_cases h : j < N
  · rw [sum_eq_single (⟨j, h⟩ : Fin N)]
    · simp [δ]
    · exact fun n _ hn => by simp [δ, Ne.symm ((Fin.ne_iff_vne _ _).mp hn)]
    · simp
  · rw [pow_eq_zero_of_le (show N ≤ 4 * j + l by omega) hu, mul_zero]
    exact sum_eq_zero fun n _ => by simp [δ, show j ≠ n.val by omega]

private theorem joined {u : R} (hu : u ^ N = 0)
    (a b : Pair k) (x y : Pair d) :
    M u a b x y =
      Matrix.of fun i j => (1 - u ^ 4) ^ (exp (d := d) 1 a.1 b.1 i) *
        ((1 - u ^ 4) ^ (exp 0 a.2 b.2 j) *
          Port.join color (left N a x) (right N b y) (fun n => u ^ (2 * index n + 1)) i j) := by
  ext i j
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j)
  all_goals
    simp [M, site, mode, entry, exp, Port.join, Port.corePair, Port.inputs, Port.outputs,
      left, right, color, index, Matrix.mul_apply, Fintype.sum_sum_type,
      show ∀ n : ℕ, 2 * (2 * n) + 1 = 4 * n + 1 by grind,
      show ∀ n : ℕ, 2 * (2 * n + 1) + 1 = 4 * n + 3 by grind]
  all_goals try exact mul_comm _ _
  · rw [← mul_assoc, ← pow_add, add_right_comm, pole hu]
  · rw [contract hu _ _ (fun n => C (a.1 i) n)]; ac_rfl
  · rw [mul_comm _ ((1 - u ^ 4) ^ _), mul_assoc, ← contract hu (x.1 i) 1 (fun n => P n (b.2 j))]
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl
  · rw [contract hu _ _ (fun n => δ (x.1 i) n)]
    by_cases h : x.1 i = y.2 j <;> simp [δ, h]
  · rw [← mul_assoc, ← pow_add, show b.1 i + 1 + a.2 j = a.2 j + b.1 i + 1 by omega,
      ← pole hu (a.2 j) (b.1 i) 3]
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl
  · rw [contract hu _ _ (fun n => P n (b.1 i))]; ac_rfl
  · rw [mul_comm _ ((1 - u ^ 4) ^ _), mul_assoc, ← contract hu (y.1 i) 3 (fun n => C (a.2 j) n)]
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl
  · rw [contract hu _ _ (fun n => δ (y.1 i) n)]
    by_cases h : y.1 i = x.2 j <;> simp [δ, h]

theorem det_scale {I : Type} [Fintype I] [DecidableEq I] (v w : I → R) (D : Matrix I I R) :
    (Matrix.of fun i j => v i * (w j * D i j)).det = (∏ i, v i) * (∏ j, w j) * D.det := by
  exact (det_mul_column v (Matrix.of fun i j => w j * D i j)).trans (by rw [det_mul_row, mul_assoc])

def power (a : Pair k) := (∑ i, (a.1 i + 1)) + ∑ i, a.2 i

/-- At the origin, the determinant separates by subsets of occupied modes. -/
theorem factor {u : R} (hu : u ^ N = 0) :
    ∃ f g : Pair k → Pair d → Finset (Channel N) → ℤ, ∀ a b x y,
    (M u a b x y).det = (1 - u ^ 4) ^ (power a + power b) *
      ∑ s : Finset (Channel N), u ^ (∑ n ∈ s, (2 * index n + 1)) * ↑(f a x s * g b y s) := by
  obtain ⟨f, g, h⟩ :=
    Port.glue (I := Half k d) (J := Channel N) color (fun n => u ^ (2 * index n + 1))
  refine ⟨fun a x => f (left N a x), fun b y => g (right N b y), fun a b x y => ?_⟩
  rw [joined hu, det_scale, h]
  simp only [← pow_add, Finset.prod_pow_eq_pow_sum, exp, power, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero, sum_const_zero, sum_add_distrib]
  congr 2
  ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
