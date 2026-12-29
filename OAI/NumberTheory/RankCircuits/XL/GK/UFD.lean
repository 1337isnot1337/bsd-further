/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.GK.Cavity
public import OAI.NumberTheory.RankCircuits.XL.GK.Ink
public import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open PowerSeries UniqueFactorizationMonoid

section Split
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Not dividing constants. -/
def slanted (P : R⟦X⟧) : Prop := ∀ c : R, c ≠ 0 → ¬ P ∣ C c

private lemma vertical {P : R⟦X⟧} (hP : Prime P) (h : ¬ slanted P) :
    ∃ c : R, Associated (C c) P := by
  unfold slanted at h
  push Not at h
  obtain ⟨c, hc, hd⟩ := h
  have := (Ideal.span_singleton_prime hP.ne_zero).mpr hP
  have hI : ((Ideal.span {P}).comap C).IsPrime := inferInstance
  obtain ⟨r, hr, pr⟩ := hI.exists_mem_prime_of_ne_bot
    ((Submodule.ne_bot_iff _).mpr ⟨c, Ideal.mem_span_singleton.mpr hd, hc⟩)
  have irr : Irreducible (C r) := by
    refine ⟨mt isUnit_iff_constantCoeff.mp (by simpa using pr.not_isUnit), fun a b e => ?_⟩
    simp only [isUnit_iff_constantCoeff]
    exact pr.irreducible.isUnit_or_isUnit (by simpa using congrArg constantCoeff e)
  exact ⟨r, (hP.irreducible.associated_of_dvd irr (Ideal.mem_span_singleton.mp hr)).symm⟩

/-- Group equal prime factors of F. Each group is associated to a constant
or is a p-th power. -/
private lemma splitter {p : ℕ} {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → p ∣ multiplicity P F) :
    ∃ c H, Associated (C c * H ^ p) F := by
  classical
  letI : StrongNormalizationMonoid R⟦X⟧ := UniqueFactorizationMonoid.strongNormalizationMonoid
  suffices ∃ c H, Associated (C c * H ^ p) (normalizedFactors F).prod by
    obtain ⟨c, H, hprod⟩ := this
    exact ⟨c, H, hprod.trans (prod_normalizedFactors hne)⟩
  rw [← (normalizedFactors F).map_id, Finset.prod_multiset_map_count]
  simp only [id_eq]
  refine Finset.prod_induction _ (fun G => ∃ c H, Associated (C c * H ^ p) G) ?_ ?_ ?_
  · rintro _ _ ⟨c, H, hH⟩ ⟨d, K, hK⟩
    refine ⟨c * d, H * K, ?_⟩
    rw [map_mul, mul_pow, mul_mul_mul_comm]
    exact hH.mul_mul hK
  · exact ⟨1, 1, by simp⟩
  intro P hmem
  have hm := Multiset.mem_toFinset.mp hmem
  have hP := prime_of_normalized_factor P hm
  by_cases hs : slanted P
  · have hd := h P hP hs
    rw [multiplicity_eq_count_normalizedFactors hP.irreducible hne,
      normalize_normalized_factor P hm] at hd
    obtain ⟨k, hk⟩ := hd
    refine ⟨1, P ^ k, ?_⟩
    rw [map_one, one_mul, hk, pow_mul']
  · obtain ⟨c, hc⟩ := vertical hP hs
    refine ⟨c ^ (normalizedFactors F).count P, 1, ?_⟩
    rw [map_pow, one_pow, mul_one]
    exact hc.pow_pow
end Split

variable {R : Subring ℂ} [IsPrincipalIdealRing R] {p : ℕ}

lemma origin_fleck {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → p ∣ multiplicity P F) :
    ∃ b, Fleck R p 1 (PowerSeries.map R.subtype F) b := by
  obtain ⟨c, H, u, rfl⟩ := splitter hne h
  -- Absorb the constant term of the unit into c.
  let a := constantCoeff (u : R⟦X⟧)
  obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mp u.isUnit)
  let A := C d * (u : R⟦X⟧)
  have ha : constantCoeff A = 1 := by
    unfold A
    rw [map_mul, constantCoeff_C, mul_comm, hd]
  have hu : C a * A = (u : R⟦X⟧) := by
    unfold A a
    rw [← mul_assoc, ← map_mul, hd, map_one, one_mul]
  rw [← hu, ← mul_assoc, mul_right_comm (C c), ← map_mul]
  refine ⟨_, c * a, (c * a).property, _, ⟨H, rfl⟩, _, ⟨A, rfl⟩,
    ⟨?_, fun i hi hi' => by omega⟩, rfl, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,ha,
      map_one]
  · rw [map_mul,map_mul,map_C,map_pow]; rfl

/-- In the power series UFD over R, a denominator dividing a p-th power
to order p already divides its base. -/
private lemma ink_of_product (hp : p ≠ 0) {G H : ℂ⟦X⟧}
    (hpow : G^p ∈ ink R) (hh : H ∈ ink R) (hn : H ≠ 0) (hm : H * G ∈ ink R) : G ∈ ink R := by
  have hj := map_injective R.subtype Subtype.val_injective
  obtain ⟨b,rfl⟩ := hh
  obtain ⟨a,ha⟩ := hm
  obtain ⟨F,hF⟩ := hpow
  obtain ⟨t,ht⟩ := (pow_dvd_pow_iff_dvd hp).mp (show b^p ∣ a^p from
    ⟨F,hj (by rw [map_pow,ha,mul_pow,map_mul,map_pow,hF])⟩)
  rw [ht,map_mul] at ha
  exact ⟨t,mul_left_cancel₀ hn ha⟩

/-- Integral closure for taking roots in the fraction field. -/
lemma ink_of_fraction_root {K : Type*} [Field K] {i : ℂ⟦X⟧ →+* K}
    (hi : Function.Injective i) (hp : p ≠ 0) {G : ℂ⟦X⟧}
    (h : fraction (i.comp (PowerSeries.map R.subtype)) (i G))
    (hpow : G^p ∈ ink R) : G ∈ ink R := by
  obtain ⟨a,b,hb,e⟩ := h
  have hn := (map_ne_zero_iff _ (map_injective R.subtype Subtype.val_injective)).mpr hb
  refine ink_of_product hp hpow ⟨b,rfl⟩ hn ⟨a,hi ?_⟩
  rw [mul_comm, map_mul]
  exact e.symm

lemma Fleck.value_zero (hp : p ≠ 0) {n} (hn : 0 < n) {G : ℂ⟦X⟧} {b}
    (h : Fleck R p n (G^p) b) (hg : G ∈ ink R) (hne : G ≠ 0) :
    b/p ∈ R := by
  obtain ⟨H,hh,z,hz,D,j,hd,rfl,rfl⟩ := h.normalized_root hp hne
  have ht : C z * D ∈ ink R := ink_of_product hp
    (by rw [mul_pow,← map_pow]; exact mul_mem (ink_C hz) hd) hh (left_ne_zero_of_mul hne) hg
  have hc : z ∈ R := by
    simpa [coeff_zero_eq_constantCoeff_apply, j.unit] using mem_ink.mp ht 0
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  rw [j.coeff_pow hn, mul_div_cancel_left₀ _ (by exact_mod_cast hp)]
  exact mem_ink.mp (ink_of_product hp hd (ink_C hc) hu ht) _

end OAI.NumberTheory.RankCircuits.XL.GK
