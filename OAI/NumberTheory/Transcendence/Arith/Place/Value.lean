/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import Mathlib.RingTheory.Valuation.Integral

/-! # Place absolute values

* Compute normalized absolute values of nonzero algebraic integers from ideal
  multiplicities and specialize to the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Uniqueness, integral elements and finite support.
-/

@[expose] public section
noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open IsDedekindDomain
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

/-- For a nonzero algebraic integer, the local degree converts the normalized
absolute value to the reciprocal norm of the `v`-part of its principal ideal. -/
lemma abv_pow_deg_of_integer {x : 𝓞 K} (hx : x ≠ 0) :
    v.abv x ^ v.deg =
      ((v.asIdeal.absNorm : ℝ) ^ multiplicity v.asIdeal (Ideal.span {x}))⁻¹ := by
  rw [abv_pow_deg]
  have h := v.mathlib.apply_mul_absNorm_pow_eq_one hx
  rw [show v.mathlib.maximalIdeal = v from
    FinitePlace.equivHeightOneSpectrum.apply_symm_apply v] at h
  exact eq_inv_of_mul_eq_one_left h

lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [abv_apply, NNReal.coe_le_one]
  exact WithZeroMulInt.toNNReal_le_one_iff v.one_lt_adicBase

lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  v.adicAbv_coe_le_one v.one_lt_adicBase x

lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal :=
  v.adicAbv_coe_eq_one_iff v.one_lt_adicBase x

/-- The multiplicity of the prime above `p` in `(p)` is `e`. Its norm is `p ^ f`,
so taking the `(e * f)`-th root gives `1 / p`. -/
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  have hp : (v.resPrime.val : 𝓞 K) ≠ 0 := by
    exact_mod_cast v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa using v.resPrime.property.ne_zero
  apply (pow_left_inj₀ (v.abv.nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)) v.deg_pos.ne').mp
  have h := v.abv_pow_deg_of_integer hp
  rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, ← he, absNorm_eq, Nat.cast_pow,
    ← pow_mul] at h
  rw [h, deg, Nat.mul_comm, inv_pow]

lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)

lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩

end FinPlace

/-- An ultrametric absolute value, viewed as a valuation. -/
private def ultraVal {R : Type*} [CommRing R] [Nontrivial R] {w : AbsoluteValue R ℝ}
    (hw : IsNonarchimedean w) : Valuation R ℝ≥0 where
  toFun x := ⟨w x, w.nonneg x⟩
  map_zero' := Subtype.ext (map_zero w)
  map_one' := Subtype.ext (map_one w)
  map_mul' x y := Subtype.ext (map_mul w x y)
  map_add_le_max' x y := le_max_iff.mpr (le_max_iff.mp (hw x y))

lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 :=
  (Valuation.integer.integers (ultraVal hw)).isIntegral_iff_v_le_one.mp hx.tower_top

namespace FinPlace

variable (v : FinPlace K)

/-- The algebraic integers of absolute value less than one determine the
equivalence class of the absolute value at `v`. -/
lemma isEquiv_iff {w : AbsoluteValue K ℝ} :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  -- The denominator lies outside the prime, so it cannot decrease the value.
  have bw : 1 ≤ w (b.val : K) := not_lt.mp ((h _).not.mp hb)
  calc
    w x ≤ w x * w (b.val : K) := le_mul_of_one_le_right (w.nonneg x) bw
    _ = w a := by rw [← map_mul, e]
    _ < 1 := (h a).mp ha

lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))

lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)

lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x

end FinPlace

namespace PPlace

lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime

/-- The prime below the maximal ideal of the valuation ring contains `p`.
This gives a nonzero prime and identifies its residue characteristic. -/
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let O := (ultraVal hw).valuationSubring
  let I : Ideal (𝓞 K) := (IsLocalRing.maximalIdeal O).comap
    ((algebraMap (𝓞 K) K).codRestrict O hle)
  have mem (x : 𝓞 K) : x ∈ I ↔ w x < 1 :=
    Ideal.mem_comap.trans (ultraVal hw).mem_maximalIdeal_iff
  have hpI : (p : 𝓞 K) ∈ I := by
    rw [mem, RingOfIntegers.coe_eq_algebraMap, map_natCast, hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have hne : I ≠ ⊥ := I.ne_bot_iff.mpr ⟨p, hpI, by exact_mod_cast h.ne_zero⟩
  let v : FinPlace K := ⟨I, inferInstance, hne⟩
  have e := (v.prime_mem_iff p h).mp hpI
  have hv := v.isEquiv_iff.mpr mem
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩

lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective

end PPlace

namespace Place

lemma range_inf : Set.range (inf (K := K)) = {v : Place K | v.IsInf} := by
  ext v
  cases v with
  | inf w => simp
  | fin w => simp [Set.mem_range]

lemma range_fin : Set.range (fin (K := K)) = {v : Place K | v.IsInf}ᶜ := by
  ext v
  cases v with
  | inf w => simp [Set.mem_range]
  | fin w => simp

lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  rw [← range_inf]
  exact Set.finite_range _

open Filter

lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩

/-- Outside finitely many places, the factors in the product formula are one. -/
lemma eventually_pow_deg_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x ^ v.deg = 1 := by
  rw [eventually_iff_fin]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  have h : ∀ᶠ w : FinitePlace K in cofinite, w x = 1 :=
    eventually_cofinite.mpr (FinitePlace.hasFiniteMulSupport hx)
  exact FinitePlace.equivHeightOneSpectrum.symm.injective.tendsto_cofinite.eventually h

lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  filter_upwards [eventually_pow_deg_eq_one hx] with v hv
  exact (pow_eq_one_iff_of_nonneg (v.abv.nonneg x) v.deg_pos.ne').mp hv

lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)

end Place

end OAI.NumberTheory.Transcendence.Arith
