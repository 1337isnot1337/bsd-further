/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.OptI
public import OAI.NumberTheory.BSD.RADCOM.KB
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Gaussian root over KB

We select once and for all the root of minus one with complex image i.
Also: integral root, restriction to valuation subrings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

def complexRootI : RootI ℂ := ⟨Complex.I, Complex.I_sq⟩

namespace RootI

variable {A B : Type*} [CommRing A] [CommRing B]
variable {K : Type*} [Field K]

instance [IsAlgClosed K] : Nonempty (RootI K) := by
  obtain ⟨x, h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  exact ⟨⟨x, h⟩⟩

theorem map_surjective (f : A →+* B) [Nonempty (RootI A)] [NoZeroDivisors B]
    : Function.Surjective (fun i : RootI A => i.map f) := by
  intro j
  obtain ⟨i⟩ := ‹Nonempty (RootI A)›
  rcases j.eq_or_eq_neg (i.map f) with rfl | rfl
  · exact ⟨i, rfl⟩
  · exact ⟨-i, i.neg_map f⟩

end RootI

/-- The root mapping to i under our complex embedding. -/
def kbRootI : RootI KB := Classical.choose (RootI.map_surjective (algebraMap KB ℂ) complexRootI)

/-- Opt in to Gaussian coefficients for M with our standard choice of root. -/
abbrev kbI : OptI KB := .some kbRootI

variable {K : Type*} [Field K]

namespace RootI

variable (i : RootI K) (R : ValuationSubring K)

theorem inv_val : i.val⁻¹ = -i.val := inv_eq_of_mul_eq_one_right i.mul_neg_eq

@[simp]
theorem val_mem : i.val ∈ R := by
  rcases R.mem_or_inv_mem i.val with h | h
  · exact h
  · rw [i.inv_val] at h
    exact neg_mem_iff.mp h

def valRestrict : RootI R := ⟨⟨i.val, i.val_mem R⟩, Subtype.ext i.sq⟩

end RootI

namespace OptI

variable (I : OptI K) (R : ValuationSubring K)

/-- The Gaussian data viewed over a valuation subring. -/
abbrev valRestrict : OptI R := ⟨I.isSome, fun h => (I.get h).valRestrict R⟩

end OptI
end OAI.NumberTheory.BSD.RADCOM
