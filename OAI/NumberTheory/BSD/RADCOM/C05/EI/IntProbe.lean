/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Unary

/-!
Testing closed conditions on integers.

* `of_scaled_integers`: a closed property of real families follows from the positive
  multiples of integer families, which are dense; `of_scaled_integers_prod` for two families.
* Order of matrices and of single-block forms on integral probes.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Energy Filter Topology

variable {ι κ : Type*}

/-- To check a closed property on real arrays it suffices to check on integer arrays
with one common positive real factor. -/
theorem of_scaled_integers (P : (ι → ℝ) → Prop) (hclosed : IsClosed {x | P x})
    (h : ∀ (r : ℝ), 0 < r → ∀ x : ι → ℤ, P (r • (fun i => (x i : ℝ)))) (x : ι → ℝ) :
    P x := by
  let f (t : ℝ) := t⁻¹ • fun i ↦ (⌊t * x i⌋ : ℝ)
  refine hclosed.mem_of_tendsto (show Tendsto f atTop (𝓝 x) from ?_)
    ((eventually_gt_atTop 0).mono (fun t ht ↦ h _ (inv_pos.mpr ht) _))
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  have hlo : Tendsto (fun t : ℝ ↦ x i - t⁻¹) atTop (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x := x i)).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [show f t i = t⁻¹ * _ from rfl, le_inv_mul_iff₀ ht, mul_sub, mul_inv_cancel₀ ht.ne']
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (inv_mul_le_iff₀ ht).mpr (Int.floor_le _)

theorem of_scaled_integers_prod
    (P : (ι → ℝ) → (κ → ℝ) → Prop) (hclosed : IsClosed {u : (ι → ℝ) × (κ → ℝ) | P u.1 u.2})
    (h : ∀ (r : ℝ),
      0 < r → ∀ (x : ι → ℤ) (y : κ → ℤ), P (r • (fun i => (x i : ℝ))) (r • (fun i => (y i : ℝ))))
    (x : ι → ℝ) (y : κ → ℝ)
    : P x y := by
  refine of_scaled_integers
    (fun z : ι ⊕ κ → ℝ => P (fun i => z (.inl i)) (fun i => z (.inr i)))
    ?_ ?_ (Sum.elim x y)
  · have hc : Continuous (fun z : ι ⊕ κ → ℝ => ((fun i => z (.inl i)), (fun i => z (.inr i)))) := by
      fun_prop
    exact hclosed.preimage hc
  · exact fun r hr z => h r hr (fun i => z (.inl i)) (fun i => z (.inr i))

namespace Energy.SymMat

variable [Fintype ι] {A B : SymMat ι}

lemma nonneg_of_ev_int
    (h : ∀ x : ι → ℤ, 0 ≤ A.ev (fun i => x i) (fun i => x i)) : 0 ≤ A := by
  apply nonneg_iff.mpr
  refine of_scaled_integers _ ?_ ?_
  · apply isClosed_le continuous_const
    simp only [ev_eq, Matrix.mulVec, dotProduct]
    fun_prop
  · intro r hr x
    rw [map_smul, map_smul, LinearMap.smul_apply]
    exact mul_nonneg hr.le (mul_nonneg hr.le (h x))

lemma le_of_ev_int
    (h : ∀ x : ι → ℤ,
      A.ev (fun i => x i) (fun i => x i) ≤ B.ev (fun i => x i) (fun i => x i)) : A ≤ B := by
  apply sub_nonneg.mp
  exact nonneg_of_ev_int (fun x => by simpa using h x)

end Energy.SymMat

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Energy.Form

variable {β : Beta}

theorem le_iff_quad_int {g h : β.Form I}
    : g ≤ h ↔ ∀ x : I → ℤ, g.quad (fun i ↦ x i) ≤ h.quad (fun i ↦ x i) :=
  ⟨fun h _ ↦ le_iff_quad.mp h _, fun h ↦ le_iff.mpr fun _ ↦ SymMat.le_of_ev_int h⟩

theorem ext_quad_int
    {g h : β.Form I} (he : ∀ x : I → ℤ, g.quad (fun i ↦ x i) = h.quad (fun i ↦ x i))
    : g = h :=
  le_antisymm (le_iff_quad_int.mpr fun x ↦ (he x).le) (le_iff_quad_int.mpr fun x ↦ (he x).ge)

end Energy.Form

theorem Beta.sum_sq_single (β : Beta) : ∑ i : I, β.sq (Pi.single i 1) = 1 := by
  ext k i j
  simp [SymMat.mat_sq, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.one_apply]

end OAI.NumberTheory.BSD.RADCOM
