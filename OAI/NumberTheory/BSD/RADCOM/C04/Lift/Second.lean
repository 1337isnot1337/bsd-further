/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.First.Arrow
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Delta
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost

/-!
# Numerical data on a second ambient restriction

The right side of the transfer. Scores are divided by Λ, and lengths
by the length of the restricting cut C. In particular height costs
scale by 1/(Λ * len C); reduction durations scale like scores.
The length scaling on `restrictedDelta` is not yet included (it will be
performed by `RankCone.delta`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.Arith
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.C04.Lift
open Filter Topology
open scoped ENNReal

variable {K : NF} {ν : FinPlace K → ℝ} (A : Arith ν)

/-- Height cost on a restriction. -/
def restrictedCost (Λ : ℝ) (C : A.L) (x : Set.Iic C) : ℝ≥0∞ :=
  ENNReal.ofReal (Λ * len C)⁻¹ * A.eht x

theorem restrictedCost_submod.{u} (A : Arith.{u} ν) [AngleAPI.{u, 0}]
    (Λ : ℝ) (C : A.L) (x y : Set.Iic C) :
    A.restrictedCost Λ C (x ⊓ y) + A.restrictedCost Λ C (x ⊔ y) ≤
      A.restrictedCost Λ C x + A.restrictedCost Λ C y := by
  unfold restrictedCost
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (A.eht_submod x y) _

/-- Restricted costs are small when the height of the cut is small against its length. -/
theorem tendsto_restrictedCost {ι : Type*} {l : Filter ι} {K : ι → NF}
    {ν : ∀ i, FinPlace (K i) → ℝ} {A : ∀ i, Arith (ν i)} {Λ ε : ι → ℝ} {C : ∀ i, (A i).L}
    (hΛ : ∀ᶠ i in l, 0 < Λ i) (hC : ∀ᶠ i in l, 0 < len (C i))
    (ht : ∀ᶠ i in l, (A i).ht (C i) ≤ ↑(ε i * Λ i * len (C i) : ℝ)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => (A i).restrictedCost (Λ i) (C i) ⊤) l (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal hε
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hΛ, hC, ht] with i hi hc ht
  have he := WithTop.coe_le_coe.mp (((A i).ht_nonneg (C i)).trans ht)
  refine (mul_le_mul_right (((A i).eht_le_ofReal (C i) he).mpr ht) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Sector data on a restriction, before scaling lengths. -/
def restrictedDelta (Λ : ℝ) (C : A.L) : SectorData (Set.Iic C) := fun p F s t x y =>
  A.delta p F s (Λ * t) x y / Λ

end OAI.NumberTheory.HeckeWeil.AR.Arith
