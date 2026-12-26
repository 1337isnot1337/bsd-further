/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Actions
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Coast
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Degree

/-!
# Horizontal roots and leading coefficients

Imports:

* Coast: fixed-field criteria and smoothness on X (cyclotomic part).
* Degree: algebraicity of X (`FieldChart.degree`).
* Actions: compatibility-friendly actions on X and V. The action on V is shown
  to work as intended in `Spool`.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open Filter Topology

variable {p : Primes} {N n k : ℕ} {x y z : X} {w : V p}

lemma Horiz.lower {L : Subfield X} {m : ℕ}
    (h : Horiz L (n*m) x) : Horiz L n x where
  mem := h.mem
  ne := h.ne
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    exact ⟨z^m, L.pow_mem hz _, by rw [← pow_mul', e]⟩

lemma Horiz.unraise {L : Subfield X} {m : ℕ}
    (h : Horiz L (n*m) (x^m)) (hm : m ≠ 0) (hx : x ∈ L) : Horiz L n x where
  mem := hx
  ne := by rintro rfl; exact h.ne (zero_pow hm)
  unit v hv := by
    obtain ⟨z,hz,e⟩ := h.unit v hv
    rw [pow_mul, ← div_pow, map_pow] at e
    exact ⟨z,hz,(pow_left_inj₀ (v.nonneg _) zero_le_one hm).mp (by rw [one_pow,e])⟩

open FieldChart HahnSeries

/-- Leading coefficient of q expansion. -/
def shine : X →*₀ ℂ where
  toFun x := (qxp x).leadingCoeff
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, leadingCoeff_mul]

lemma shine_apply (x) : shine x = (qxp x).leadingCoeff := rfl

lemma shine_const (c) : shine (constX c) = c := by
  rw [shine_apply, qxp_constX]
  simp

lemma shine_mem {K : Subfield ℂ} (hx : x ∈ based K) : shine x ∈ K := by
  rw [shine_apply, leadingCoeff_eq]
  exact mem_based.mp hx _

section

lemma shine_diag (σ) (x) : shine (diagAct σ x) = σ (shine x) := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' := (map_ne_zero (diagAct σ)).mpr hx
  have o : (qxp (diagAct σ x)).order = (qxp x).order := by
    apply le_antisymm <;> apply order_le_of_coeff_ne_zero
    · rw [diagAct_coeff]
      exact (map_ne_zero _).mpr (coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx))
    · apply (map_ne_zero σ).mp
      rw [← diagAct_coeff]
      exact coeff_order_eq_zero.not.mpr ((map_ne_zero _).mpr hx')
  rw [shine_apply, shine_apply, leadingCoeff_eq, leadingCoeff_eq, o, diagAct_coeff]

end

end OAI.NumberTheory.RankCircuits.XL.Analytic
