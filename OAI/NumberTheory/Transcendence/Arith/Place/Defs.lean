/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` is the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

@[expose] public section
noncomputable section

-- APIs intended for uniform use over number fields

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/--
Finite places, represented as prime ideals. Use the abbrev to
enable dot notation.
-/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
  | inf (v : InfinitePlace K)
  | fin (v : FinPlace K)

variable {K}

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes := ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

open scoped NNReal

lemma mathlib_apply (x : K) :
    v.mathlib x = (WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K x) : ℝ) := by
  rw [mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding']

lemma one_lt_adicBase : 1 < (v.resPrime.val : ℝ≥0) ^ (v.e : ℝ)⁻¹ :=
  NNReal.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (Nat.cast_pos.mpr v.e_pos))

/-- The absolute value extending the usual p-adic one. We use the
`e`-th root of the residue characteristic `p` as the base. -/
def abv : AbsoluteValue K ℝ := v.adicAbv v.one_lt_adicBase

lemma abv_apply (x : K) :
    v.abv x = (WithZeroMulInt.toNNReal (ne_zero_of_lt v.one_lt_adicBase)
      (v.valuation K x) : ℝ) := rfl

lemma isNonarchimedean : IsNonarchimedean v.abv :=
  v.isNonarchimedean_adicAbv v.one_lt_adicBase

/-- Raising the normalized absolute value to the local degree recovers Mathlib's
normalization, with base `N(v) = p ^ f`. -/
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x := by
  have hbase : ((v.resPrime.val : ℝ≥0) ^ (v.e : ℝ)⁻¹) ^ v.deg = v.asIdeal.absNorm := by
    rw [deg, pow_mul, NNReal.rpow_inv_natCast_pow _ v.e_pos.ne', absNorm_eq, Nat.cast_pow]
  rw [abv_apply, mathlib_apply, ← NNReal.coe_pow]
  by_cases hx : v.valuation K x = 0
  · simp [hx, v.deg_pos.ne']
  rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
    ← zpow_natCast, zpow_comm, zpow_natCast, hbase]

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ :=
  match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ :=
  match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes :=
  match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl

end

lemma deg_pos : 0 < v.deg := by
  cases v <;> first | exact InfinitePlace.mult_pos | exact FinPlace.deg_pos _

lemma weight_pos : 0 < v.weight :=
  div_pos (Nat.cast_pos.mpr v.deg_pos) (Nat.cast_pos.mpr Module.finrank_pos)

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal :=
  v.adicAbv_coe_lt_one_iff v.one_lt_adicBase x

namespace Place

variable (v : Place K)

/-- Completion at the normalized absolute value. -/
abbrev Completion := AbsoluteValue.Completion v.abv

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  intro x
  apply closure_mono _ (UniformSpace.Completion.denseRange_coe x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
