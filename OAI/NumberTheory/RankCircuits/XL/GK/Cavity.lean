/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

variable {R : Type*} [CommRing R] {P f : R} {n : ℕ}

/-- f behaves like an nth power times a unit at P. -/
def Cavity (n : ℕ) (P f : R) : Prop :=
  ∃ a b c d : R, b ≠ 0 ∧ ¬ P ∣ c ∧ ¬ P ∣ d ∧ f * d * b ^ n = c * a ^ n

lemma Cavity.of_mul {s : R} (hP : Prime P) (hs : ¬ P ∣ s)
    (h : Cavity n P (f*s)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,b,c,s*d,hb,hc,hP.not_dvd_mul hs hd, by rw [← mul_assoc f, e]⟩

lemma Cavity.of_mul_pow [IsDomain R] {s : R} (hs : s ≠ 0)
    (h : Cavity n P (f*s^n)) : Cavity n P f := by
  obtain ⟨a,b,c,d,hb,hc,hd,e⟩ := h
  exact ⟨a,s*b,c,d,mul_ne_zero hs hb,hc,hd, by rw [mul_pow, ← e]; ac_rfl⟩

/-- Choose a minimal denominator among those obtained by cancelling a common factor.
Any nonunit dividing both remaining terms would give a smaller denominator. -/
private lemma reduce_fraction [IsDomain R] [WfDvdMonoid R] (a b : R) (hb : b ≠ 0) :
    ∃ u v t, a = u * t ∧ b = v * t ∧ IsRelPrime u v := by
  obtain ⟨v, ⟨u, t, rfl, rfl⟩, minimal⟩ := wellFounded_dvdNotUnit.has_min
    {v : R | ∃ u t, a = u * t ∧ b = v * t} ⟨b, a, 1, (mul_one _).symm, (mul_one _).symm⟩
  refine ⟨u, v, t, rfl, rfl, ?_⟩
  rintro d ⟨x, rfl⟩ ⟨y, rfl⟩
  by_contra hd
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
  exact minimal y ⟨x, d * t, by ac_rfl, by ac_rfl⟩ ⟨hy, d, hd, mul_comm _ _⟩

lemma Cavity.dvd_pow [IsDomain R] [WfDvdMonoid R] (h : Cavity n P f) (hP : Prime P)
    (hf : P ∣ f) : P^n ∣ f := by
  obtain ⟨a, b, c, d, hb, hc, hd, e⟩ := h
  obtain ⟨u, v, t, rfl, rfl, huv⟩ := reduce_fraction a b hb
  rw [mul_pow, mul_pow, ← mul_assoc (f * d), ← mul_assoc c] at e
  have eq := mul_right_cancel₀ (pow_ne_zero n (right_ne_zero_of_mul hb)) e
  have hcu : P ∣ c * u ^ n := by
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _
  have hu : P ∣ u := hP.dvd_of_dvd_pow ((hP.dvd_or_dvd hcu).resolve_left hc)
  have hv : ¬ P ∣ v ^ n := fun h => hP.not_isUnit (huv hu (hP.dvd_of_dvd_pow h))
  apply hP.pow_dvd_of_dvd_mul_right _ hd
  apply hP.pow_dvd_of_dvd_mul_right _ hv
  rw [eq]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu _) _

variable {K : Type*} [Field K]

/-- In the embedded fraction field. -/
def fraction (i : R →+* K) (x : K) : Prop := ∃ a b : R, b ≠ 0 ∧ x * i b = i a

/-- Localization as subring of K. -/
def apart (i : R →+* K) (hP : Prime P) : Subring K where
  carrier := {x | ∃ a b, ¬ P ∣ b ∧ x * i b = i a}
  one_mem' := ⟨1, 1, hP.not_dvd_one, one_mul _⟩
  zero_mem' := ⟨0, 1, hP.not_dvd_one, by simp⟩
  neg_mem' := by
    rintro x ⟨a, b, h, e⟩
    exact ⟨-a, b, h, by simp [e]⟩
  mul_mem' := by
    rintro x y ⟨a, b, h, e⟩ ⟨c, d, k, g⟩
    exact ⟨a * c, b * d, hP.not_dvd_mul h k, by rw [map_mul, mul_mul_mul_comm, e, g, map_mul]⟩
  add_mem' := by
    rintro x y ⟨a, b, h, e⟩ ⟨c, d, k, g⟩
    exact ⟨
      a * d + c * b,
      b * d,
      hP.not_dvd_mul h k,
      by simp only [map_add, map_mul, add_mul, ← e, ← g]; ring
    ⟩

lemma fraction.apart_or_inv [IsDomain R] [WfDvdMonoid R] {i : R →+* K}
    (hi : Function.Injective i) (hP : Prime P)
    {x} (h : fraction i x) : x ∈ apart i hP ∨ x⁻¹ ∈ apart i hP := by
  by_cases hx : x = 0
  · exact .inl (hx.symm ▸ zero_mem _)
  obtain ⟨a, b, hb, e⟩ := h
  obtain ⟨u, v, t, rfl, rfl, huv⟩ := reduce_fraction a b hb
  rw [map_mul, map_mul, ← mul_assoc] at e
  have eq := mul_right_cancel₀ ((map_ne_zero_iff i hi).mpr (right_ne_zero_of_mul hb)) e
  by_cases hv : P ∣ v
  · have hu : ¬ P ∣ u := fun h => hP.not_isUnit (huv h hv)
    exact .inr ⟨v, u, hu, by rw [← eq, inv_mul_cancel_left₀ hx]⟩
  · exact .inl ⟨u, v, hv, eq⟩

lemma cavity_apart {i : R →+* K} (hi : Function.Injective i) (hP : Prime P)
    {x y : K} (hx : fraction i x) (h : y ∈ apart i hP) (h' : y⁻¹ ∈ apart i hP)
    (hne : y ≠ 0) (e : i f = y * x^n) : Cavity n P f := by
  obtain ⟨a,b,hb,ex⟩ := hx
  obtain ⟨c,d,hd,ey⟩ := h
  obtain ⟨r,s,hs,ey'⟩ := h'
  have er : r*c = s*d := hi (by rw [map_mul,map_mul,← ey',← ey,mul_mul_mul_comm,
    inv_mul_cancel₀ hne,one_mul])
  refine ⟨a,b,c,d,hb,fun hc => hP.not_dvd_mul hs hd
    (er ▸ dvd_mul_of_dvd_right hc _),hd,hi ?_⟩
  rw [map_mul,map_mul,map_pow,map_mul,map_pow,← ex,← ey,mul_pow,e]
  ac_rfl

/-- A valuation on T induced by P. -/
def apartVal
    [IsDomain R] [WfDvdMonoid R]
    {i : R →+* K} (hi : Function.Injective i)
    (hP : Prime P)
    {T : Type*} [Field T]
    {j : T →+* K} (h : ∀ x, fraction i (j x))
    : ValuationSubring T where
  toSubring := (apart i hP).comap j
  mem_or_inv_mem' x := by simpa [Subring.mem_comap] using (h x).apart_or_inv hi hP

end OAI.NumberTheory.RankCircuits.XL.GK
