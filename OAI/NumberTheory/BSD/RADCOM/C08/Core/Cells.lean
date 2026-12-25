/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-!
# Frequency oscillation

Uniform relative oscillation estimates for the frequency `Z.R`.
-/

public section
noncomputable section
open Set
namespace OAI.NumberTheory.BSD.RADCOM

/-- On a short log-shift a bounded thickness need increase only slightly
to compensate for frequency. -/
lemma exists_exp_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s t a : ℝ⦄, s ≤ t + δ → 0 ≤ a → a ≤ M →
      Real.exp s * a ≤ Real.exp t * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ : ∃ δ > 0, (Real.exp δ - 1) * M < ε := by
    have h' : ∀ᶠ d in nhds (0:ℝ), (Real.exp d - 1) * M < ε :=
      ((Real.continuous_exp.sub continuous_const).mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (by simpa using hε))
    exact (eventually_mem_nhdsWithin.and (h'.filter_mono (nhdsWithin_le_nhds
      (s := Ioi (0:ℝ))))).exists
  refine ⟨δ,hδ,?_⟩
  intro s t a hst ha haM
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) ha).trans ?_
  rw [Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos t).le
  rw [← sub_le_iff_le_add', ← sub_one_mul]
  exact (mul_le_mul_of_nonneg_left haM (sub_nonneg.mpr (Real.one_le_exp hδ.le))).trans h.le

namespace Z

variable {G : QGroup} {x y : Z G}

lemma dist_t_le (x y : Z G) : dist x.t y.t ≤ dist x y :=
  (le_max_left _ _).trans_eq (dist_eq ..).symm

lemma t_le_add {d : ℝ} (h : dist x y ≤ d) : x.t ≤ y.t + d :=
  sub_le_iff_le_add'.mp <| (le_abs_self _).trans ((dist_t_le ..).trans h)

/-- Smaller metric-scale variation gives uniform additive slack when
working with frequency times thickness. -/
lemma exists_R_mul_le (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x y : Z G⦄ ⦃a : ℝ⦄, dist x y ≤ δ → 0 ≤ a → a ≤ M →
      x.R * a ≤ y.R * (a + ε) := by
  obtain ⟨δ,hδ,h⟩ := exists_exp_mul_le M hε
  exact ⟨δ,hδ,fun _ _ _ hxy => h (t_le_add hxy)⟩

end Z
end OAI.NumberTheory.BSD.RADCOM
