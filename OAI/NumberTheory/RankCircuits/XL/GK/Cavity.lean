/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

variable {R : Type*} [CommRing R] {P f : R} {n : ℕ}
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
  -- A minimal denominator cannot share the factor P with its numerator.
  obtain ⟨a, b, hb, e⟩ := h
  obtain ⟨v, ⟨hv, u, eq⟩, minimal⟩ := wellFounded_dvdNotUnit.has_min
    {v : R | v ≠ 0 ∧ ∃ u, x * i v = i u} ⟨b, hb, a, e⟩
  by_cases hd : P ∣ v
  · have hu : ¬ P ∣ u := by
      rintro ⟨r, rfl⟩
      obtain ⟨s, rfl⟩ := hd
      have hs := right_ne_zero_of_mul hv
      refine minimal s ⟨hs, r, ?_⟩ ⟨hs, P, hP.not_isUnit, mul_comm _ _⟩
      rw [map_mul, map_mul, mul_left_comm] at eq
      exact mul_left_cancel₀ ((map_ne_zero_iff i hi).mpr hP.ne_zero) eq
    exact .inr ⟨v, u, hu, by rw [← eq, inv_mul_cancel_left₀ hx]⟩
  · exact .inl ⟨u, v, hd, eq⟩

/-- If f is nonzero and equals a unit at P times the nth power of a fraction,
then n divides the multiplicity of P in f. -/
lemma dvd_multiplicity_of_apart [IsDomain R] [WfDvdMonoid R]
    {i : R →+* K} (hi : Function.Injective i) (hP : Prime P)
    (hf : f ≠ 0) {x y : K} (hx : fraction i x)
    (h : y ∈ apart i hP) (h' : y⁻¹ ∈ apart i hP)
    (e : i f = y * x ^ n) : n ∣ multiplicity P f := by
  have hne := left_ne_zero_of_mul (e ▸ (map_ne_zero_iff i hi).mpr hf)
  obtain ⟨a, b, hb, ex⟩ := hx
  obtain ⟨c, d, hd, ey⟩ := h
  obtain ⟨r, s, hs, ey'⟩ := h'
  have er : r * c = s * d := hi (by
    rw [map_mul, map_mul, ← ey', ← ey, mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul])
  have hc : ¬ P ∣ c := fun h => hP.not_dvd_mul hs hd (er ▸ dvd_mul_of_dvd_right h _)
  have eq : f * d * b ^ n = c * a ^ n := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_mul, map_pow, ← ex, ← ey, mul_pow, e]
    ac_rfl
  -- The numerator and denominator of the unit both contribute zero.
  have orders := congrArg (emultiplicity P) eq
  simp only [emultiplicity_mul hP, emultiplicity_eq_zero.mpr hc,
    emultiplicity_eq_zero.mpr hd, add_zero, zero_add] at orders
  have finite {t : R} (ht : t ≠ 0) : emultiplicity P t ≠ ⊤ :=
    finiteMultiplicity_iff_emultiplicity_ne_top.mp (.of_prime_left hP ht)
  have counts : multiplicity P f + n * multiplicity P b = n * multiplicity P a := by
    have hnat := congrArg ENat.toNat orders
    rw [ENat.toNat_add (finite hf) (finite (pow_ne_zero n hb))] at hnat
    simpa only [multiplicity, emultiplicity_pow hP, ENat.toNat_mul, ENat.toNat_natCast] using hnat
  rw [Nat.dvd_add_iff_left (dvd_mul_right n (multiplicity P b)), counts]
  exact dvd_mul_right n _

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
