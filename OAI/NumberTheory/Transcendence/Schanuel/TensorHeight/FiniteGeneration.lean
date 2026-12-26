/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Finite generation and grouping words into blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

/-- Nonnegative-weight lines of a finitely generated inventory. -/
def cut (w : M →* Multiplicative ℤ) (P : Submonoid M) : Submonoid M where
  carrier := {x ∈ P | 0 ≤ toAdd (w x)}
  one_mem' := ⟨P.one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, k⟩
    exact ⟨P.mul_mem hx hy, by rw [map_mul, toAdd_mul]; exact add_nonneg h k⟩

/-- Gordan's lemma, here with a single inequality. -/
theorem fg_cut (w : M →* Multiplicative ℤ) {P : Submonoid M} (hP : P.FG) : (cut w P).FG := by
  obtain ⟨s, rfl⟩ := hP
  -- Use multiplicity vectors on s plus a slot for leftover weight.
  let G := Multiplicative (Option s → ℕ)
  have : WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval : G →* M := {
    toFun := fun x => ∏ a : s, (a:M) ^ (toAdd x (some a))
    map_one' := by simp [G]
    map_mul' x y :=
      (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun _ _ => (pow_add ..).symm)).symm
  }
  let balance : G →* Multiplicative ℤ := {
    toFun := fun x => ofAdd (toAdd x none)
    map_one' := rfl
    map_mul' _ _ := congrArg ofAdd (Int.natCast_add ..)
  }
  suffices cut w (Submonoid.closure s) = Submonoid.map eval ((w.comp eval).eqLocusM balance) by
    rw [this]
    exact (Submonoid.fg_eqLocusM ..).map _
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
    let v : G := ofAdd (fun i => i.elim a (fun j => n j))
    have eq : eval v = x := (s.prod_attach (fun i => i ^ n i)).trans hn
    refine ⟨v, ?_, eq⟩
    change w (eval v) = ofAdd (a : ℤ)
    rw [eq, ← ha]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Submonoid.prod_mem _ fun a _ => pow_mem (Submonoid.subset_closure a.property) _, ?_⟩
    change w (eval v) = balance v at hv
    rw [hv]
    exact Int.natCast_nonneg _

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
