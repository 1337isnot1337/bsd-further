/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Upper
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.LambertData

/-!
# Weight-normalized elliptic functions

`weierX`, `weierY` are ℘ and its derivative normalized with powers
of 2πi, so they admit the arithmetic Lambert series expansions.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / ω ^ 2

def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / ω ^ 3

/-- Multiplication in the upper half-plane (for positive M). -/
def times (M : ℕ) (τ : ℍ) : ℍ := ofComplex (M * (τ : ℂ))

lemma coe_times {M : ℕ} (hM : 0 < M) (τ : ℍ) :
    (times M τ : ℂ) = M * (τ : ℂ) := by
  rw [times, ofComplex_apply_of_im_pos]
  simpa using mul_pos (Nat.cast_pos.mpr hM) τ.im_pos

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
