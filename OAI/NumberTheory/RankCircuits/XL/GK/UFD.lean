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
    ∃ c : R, ¬ IsUnit (C c) ∧ C c ∣ P := by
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
  exact ⟨r, irr.not_isUnit, hP.irreducible.dvd_symm irr (Ideal.mem_span_singleton.mp hr)⟩

private lemma splitter {p : ℕ} (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ c H A, constantCoeff A = 1 ∧ F = C c * H^p * A := by
  induction F using (wellFounded_dvdNotUnit (α := R⟦X⟧)).induction with
  | h F ih =>
    by_cases hu : IsUnit F
    · obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mp hu)
      refine ⟨constantCoeff F, 1, C d * F, ?_, ?_⟩
      · rw [map_mul,constantCoeff_C,mul_comm,hd]
      · rw [one_pow, mul_one, ← mul_assoc, ← map_mul, hd, map_one, one_mul]
    obtain ⟨P,hi,hd⟩ := WfDvdMonoid.exists_irreducible_factor hu hne

    have hP := hi.prime
    by_cases hs : slanted P
    · obtain ⟨G,e⟩ := (h P hP hs).dvd_pow hP hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hp' : ¬ IsUnit (P^p) := mt (isUnit_pow_iff hp).mp hP.not_isUnit
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hp',e⟩ hg
        (fun Q hq sq => Cavity.of_mul_pow hP.ne_zero (e ▸ h Q hq sq))
      exact ⟨c,H*P,A,hA,by rw [e,d,mul_pow]; ac_rfl⟩
    · obtain ⟨b,hb,hbd⟩ := vertical hP hs
      obtain ⟨G,e⟩ := hbd.trans hd
      rw [mul_comm] at e
      have hg := left_ne_zero_of_mul (e ▸ hne)
      have hb' : b ≠ 0 := by rintro rfl; rw [map_zero,mul_zero] at e; exact hne e
      obtain ⟨c,H,A,hA,d⟩ := ih G ⟨hg,_,hb,e⟩ hg
        (fun Q hq sq => Cavity.of_mul hq (sq b hb') (e ▸ h Q hq sq))
      exact ⟨c*b,H,A,hA,by rw [e,d,map_mul]; ac_rfl⟩
end Split

variable {R : Subring ℂ} [IsPrincipalIdealRing R] {p : ℕ}

lemma origin_fleck (hp : p ≠ 0) {F : R⟦X⟧} (hne : F ≠ 0)
    (h : ∀ P, Prime P → slanted P → Cavity p P F) :
    ∃ b, Fleck R p 1 (PowerSeries.map R.subtype F) b := by
  obtain ⟨c,H,A,ha,rfl⟩ := splitter hp hne h
  refine ⟨_,c,c.property,_,⟨H,rfl⟩,_,⟨A,rfl⟩,⟨?_,by intros; omega⟩,rfl,?_⟩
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
