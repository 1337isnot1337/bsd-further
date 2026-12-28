/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Integral boxes
-/

@[expose] public section
noncomputable section

open NumberField Real
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil

section
variable (K : Type*) [Field K] [NumberField K]

/-- Absolute degree of `K` as a real number. -/
def absDeg : ℝ := Module.finrank ℚ K

theorem one_le_absDeg : 1 ≤ absDeg K := by
  unfold absDeg; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)

theorem absDeg_pos : 0 < absDeg K := zero_lt_one.trans_le (one_le_absDeg K)
end

namespace Tile
variable {K : Type} [Field K] [NumberField K]

/-- Integral basis indices. -/
abbrev I (K : Type) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)

variable (K)

lemma card_I : Fintype.card (I K) = Module.finrank ℚ K :=
  (Module.finrank_eq_card_basis (integralBasis K)).symm

/-- Integral basis coordinates. -/
def coord : 𝓞 K ≃+ (I K → ℤ) := (RingOfIntegers.basis K).equivFun.toAddEquiv

/-- Minkowski embedding. -/
def arch : 𝓞 K →+* mixedEmbedding.mixedSpace K := (mixedEmbedding K).comp (algebraMap (𝓞 K) K)

/-- Same basis over ℝ. -/
def lin : mixedEmbedding.mixedSpace K ≃L[ℝ] (I K → ℝ) :=
  (mixedEmbedding.latticeBasis K).equivFun.toContinuousLinearEquiv

lemma lin_arch (x : 𝓞 K) (i) :
    lin K (arch K x) i = coord K x i := by
  change (mixedEmbedding.latticeBasis K).equivFun (mixedEmbedding K (algebraMap _ K x)) _ =
    ((RingOfIntegers.basis K).equivFun x i : ℝ)
  rw [Module.Basis.equivFun_apply, mixedEmbedding.latticeBasis_repr_apply,
    integralBasis_repr_apply]
  simp

variable {K}

lemma norm_arch_le (x : 𝓞 K) (r : ℝ) :
    ‖arch K x‖ ≤ r ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ r := by
  change ‖mixedEmbedding K ↑x‖ ≤ _ ↔ _
  simp only [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.normAtPlace_apply,
    Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]
  have onto : Function.Surjective (InfinitePlace.mk (K := K)) :=
    fun w => ⟨w.embedding, w.mk_embedding⟩
  exact onto.forall

variable (K)

/-- Coordinate distortion. -/
def cd : ℝ := max 1 (max ‖(lin K).toContinuousLinearMap‖ ‖(lin K).symm.toContinuousLinearMap‖)

lemma one_le_cd : 1 ≤ cd K := le_max_left ..

lemma cd_pos : 0 < cd K := zero_lt_one.trans_le (one_le_cd K)

variable {K}

lemma coord_le (x : 𝓞 K) (i) :
    |(coord K x i : ℝ)| ≤ cd K * ‖arch K x‖ := by
  rw [← lin_arch, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  exact (lin K).toContinuousLinearMap.le_of_opNorm_le
    ((le_max_left ..).trans (le_max_right ..)) _

lemma arch_le_coord (x : 𝓞 K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |(coord K x i : ℝ)| ≤ r) :
    ‖arch K x‖ ≤ cd K * r := by
  rw [← (lin K).symm_apply_apply (arch K x)]
  refine (lin K).symm.toContinuousLinearMap.le_of_opNorm_le_of_le
    ((le_max_right ..).trans (le_max_right ..)) ?_
  simpa only [pi_norm_le_iff_of_nonneg hr, lin_arch, Real.norm_eq_abs] using h

/-- Letter group of the box register. -/
abbrev Box (K : Type) [Field K] [NumberField K] (n : ℕ) := I K → ZMod n

/-- Project coordinates mod the side. -/
def code (K : Type) [Field K] [NumberField K] (n : ℕ) : 𝓞 K →+ Box K n :=
  ((Int.castAddHom (ZMod n)).compLeft (I K)).comp (coord K).toAddMonoidHom

variable {n m : ℕ}

lemma code_apply (x : 𝓞 K) (i) : code K n x i = coord K x i := rfl

/-- Centered representatives. -/
def read (a : Box K n) : 𝓞 K := (coord K).symm fun i => (a i).valMinAbs

@[simp] lemma coord_read (a : Box K n) (i) :
    coord K (read a) i = (a i).valMinAbs :=
  congrFun ((coord K).apply_symm_apply _) _

@[simp] lemma code_read (a : Box K n) : code K n (read a) = a := by
  ext; rw [code_apply, coord_read, ZMod.coe_valMinAbs]

lemma read_inj : Function.Injective (read : Box K n → _) :=
  (show Function.LeftInverse (code K n) read from code_read).injective

variable [NeZero n]

lemma log_card_box : log (Nat.card (Box K n)) = absDeg K * log n := by
  simp [Box, Nat.card_eq_fintype_card, ZMod.card, card_I, log_pow, absDeg]

lemma coord_read_le (a : Box K n) (i) : |(coord K (read a) i : ℝ)| ≤ n / 2 := by
  have bound := Set.Ioc_subset_Icc_self (a i).valMinAbs_mem_Ioc
  rw [Set.mem_Icc, ← abs_le, abs_mul, abs_two] at bound
  rw [coord_read, le_div_iff₀ zero_lt_two]
  exact_mod_cast bound

lemma arch_read_le (a : Box K n) : ‖arch K (read a)‖ ≤ cd K * (n / 2) :=
  arch_le_coord _ (by positivity) (coord_read_le a)

lemma read_code (x : 𝓞 K) (h : ∀ i, |(coord K x i : ℝ)| < n / 2) :
    read (code K n x) = x := by
  apply (coord K).injective
  ext i
  rw [coord_read, ZMod.valMinAbs_spec]
  refine ⟨rfl, Set.Ioo_subset_Ioc_self ?_⟩
  rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_two]
  exact_mod_cast (lt_div_iff₀ zero_lt_two).mp (h i)

omit [NeZero n] in
lemma code_ker {x : 𝓞 K} (h : code K n x = 0) :
    ∃ y, x = n • y := by
  choose z hz using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (show (coord K x i : ZMod n) = 0 from congrFun h i)
  refine ⟨(coord K).symm z, (coord K).injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  ext i; rw [Pi.smul_apply, nsmul_eq_mul, hz i]

end Tile
end OAI.NumberTheory.HeckeWeil
