/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spindle.Base
import OAI.NumberTheory.RankCircuits.Place.Uniformizer
import Mathlib.RingTheory.LocalRing.RingHom.Basic

public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open IsLocalRing Polynomial

private def center (p : Nat.Primes) (f : ℕ+) : Ideal (Base p f)[X] :=
  (maximalIdeal _).comap constantCoeff

private instance (p : Nat.Primes) (f : ℕ+) : (center p f).IsPrime :=
  inferInstanceAs (((maximalIdeal _).comap constantCoeff).IsPrime)

def Surface (p : Nat.Primes) (f : ℕ+) := Localization.AtPrime (center p f)

namespace Surface

variable {p : Nat.Primes} {f : ℕ+}

local notation "B" => Base p f
local notation "R" => Surface p f
local notation "S" => Ideal.primeCompl (center p f)

@[no_expose]
instance : CommRing R := inferInstanceAs (CommRing (Localization S))
instance : IsDomain R := inferInstanceAs (IsDomain (Localization S))
instance : IsLocalRing R := inferInstanceAs (IsLocalRing (Localization S))
instance : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (Localization S))

private local instance : Algebra B[X] R := inferInstanceAs (Algebra B[X] (Localization S))
private local instance : IsLocalization S R := inferInstanceAs (IsLocalization S (Localization S))

def inB : B →+* R := (algebraMap B[X] R).comp C
def u : R := algebraMap B[X] R X

private lemma coeff_unit (y : S) : IsUnit (constantCoeff y.val) :=
  notMem_maximalIdeal.mp y.prop

def con : R →+* B := IsLocalization.lift coeff_unit

private lemma con_map (x : B[X]) : con (algebraMap B[X] R x) = constantCoeff x :=
  IsLocalization.lift_eq ..

@[simp] lemma con_inB (x : B) : con (inB x) = x := by simp [inB,con_map]
@[simp] lemma con_u : con (u : R) = 0 := by simp [u,con_map]

lemma u_dvd (x : R) : u ∣ x ↔ con x = 0 := by
  constructor
  · rintro ⟨_,rfl⟩; simp
  intro h
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj S x
  apply (IsLocalization.map_units R b).dvd_mul_right.mp
  rw [e]
  apply _root_.map_dvd
  apply X_dvd_iff.mpr
  change constantCoeff a = _
  rw [← con_map,← e,map_mul,h,zero_mul]

/-- A prime polynomial in the center stays prime after localization. -/
private lemma prime_map {g : B[X]} (hg : Prime g) (hc : ¬ IsUnit (constantCoeff g)) :
    Prime (algebraMap B[X] R g) := by
  have inj := IsLocalization.injective R (center p f).primeCompl_le_nonZeroDivisors
  apply (Ideal.span_singleton_prime ((map_ne_zero_iff _ inj).mpr hg.ne_zero)).mp
  have : (Ideal.span {g}).IsPrime := Ideal.isPrime_span_singleton_of_prime hg
  have hle : Ideal.span {g} ≤ center p f := (Ideal.span_singleton_le_iff_mem _).mpr hc
  have h : ((Ideal.span {g}).map (algebraMap B[X] R)).IsPrime :=
    (center p f).isPrime_map_of_isLocalizationAtPrime hle
  simpa only [Ideal.map_span, Set.image_singleton] using h

lemma u_prime : Prime (u : R) :=
  prime_map prime_X (by simp)

lemma p_prime : Prime (p.val : R) := by
  have hp := prime_C_iff.mpr (Base.p_prime (p := p) (f := f))
  simpa using prime_map hp (by simpa using (Base.p_not_unit (p := p) (f := f)))

lemma u_ndvd : ¬ u ∣ (p.val : R) := by
  rw [u_dvd,map_natCast]; exact Base.p_prime.ne_zero

lemma p_ndvd : ¬ (p.val : R) ∣ u :=
  mt (p_prime.irreducible.dvd_symm u_prime.irreducible) u_ndvd

lemma unit (x : R) : IsUnit x ↔ IsUnit (con x) := by
  have := IsLocalHom.of_surjective (con : R →+* B) (fun a => ⟨inB a, con_inB a⟩)
  exact (isUnit_map_iff con x).symm

/-- If the constant term of `y` generates `(p)`, then `y` and `u` generate
the maximal ideal. -/
lemma maximal_of_con {y : R} (hy : Associated (con y) (p.val : B)) :
    maximalIdeal R = Ideal.span {y, u} := by
  ext x
  change ¬ IsUnit x ↔ _
  rw [unit, ← Base.p_dvd, ← hy.dvd_iff_dvd_left, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := (u_dvd (x - y * inB a)).mpr (by simp [ha])
    refine ⟨inB a, b, ?_⟩
    rw [mul_comm _ y, mul_comm b, ← hb, add_comm, sub_add_cancel]
  · rintro ⟨a, b, rfl⟩
    simp

lemma maximal : maximalIdeal R = Ideal.span {(p.val : R), u} :=
  maximal_of_con (by simp)

lemma residue_card : 1 < Nat.card (R ⧸ maximalIdeal R) := by
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  have h (x : R ⧸ maximalIdeal R) : x ^ p.val ^ f.val = x := by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow,Ideal.Quotient.eq]
    apply mt (unit _).mp
    rw [map_sub,map_pow, ← Base.p_dvd]
    exact Base.mod_p _
  have := (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt f.pos.ne') h).1
  exact Finite.one_lt_card

lemma exists_map (t : Ainf p) (ht : ‖W.ghost 0 t‖ < 1) :
    ∃ F : R →+* Ainf p, F u = t ∧ ∀ a, F (inB a) = Base.inc a := by
  let g := eval₂RingHom (Base.inc (f:=f)) t
  have h (y : S) : IsUnit (g y.val) := by
    -- The constant term has norm one and the multiple of X has smaller norm.
    have hC : ‖W.ghost 0 (g (C (y.val.coeff 0)))‖ = 1 := by
      rw [← W.unit_ghost]
      have ha : IsUnit (y.val.coeff 0) := coeff_unit y
      simpa [g] using ha.map Base.inc
    have hX : g X = t := by simp [g]
    rw [← X_mul_divX_add y.val, map_add, W.unit_ghost _ 0, map_add, ← hC]
    apply cp_norm_eq_of_sub_lt
    rw [add_sub_cancel_right, hC, map_mul, hX, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (W.norm_ghost_le ..)).trans_lt ht
  refine ⟨IsLocalization.lift h, ?_, ?_⟩
  · rw [u,IsLocalization.lift_eq]; simp [g]
  · intro a; rw [inB,RingHom.comp_apply,IsLocalization.lift_eq]; simp [g]

end Surface

end OAI.NumberTheory.RankCircuits.Spindle
