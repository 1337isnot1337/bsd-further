/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.SepTheory
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Dense
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Exhaust
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Approx

/-!
# Approximating profiles and low translates by regular profiles
-/

open Filter Set MeasureTheory
open scoped Topology

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST

open Profile

variable {G : QGroup}

private lemma continuous_layerable : Layerable (fun P : Profile G => Continuous P) where
  sup _ _ hP hQ := hP.sup hQ
  inf _ _ hP hQ := hP.inf hQ
  bump z U hU h δ hh hδ := by
    obtain ⟨P, hp, bound, supp, peak⟩ := Coset.profile_taper
      (isCompact_singleton (x := z)) isOpen_interior
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hU)) (add_pos hh hδ).le
    exact ⟨P, hp, hp.lowerSemicontinuous, subset_closure.trans (supp.trans interior_subset),
      P.height_le_iff.mpr bound, (lt_add_of_pos_right h hδ).trans_eq (peak z rfl).symm⟩

/-- A strict integral lower bound already holds for a continuous profile compactly below P. -/
lemma exists_continuous_below {P : Profile G} (hl : P.Lsc)
    {μ : Measure (Z G)} [IsFiniteMeasureOnCompacts μ] {a : ℝ} (ha : a < ∫ z, P z ∂μ) :
    ∃ Q : Profile G, Continuous Q ∧ Q ≪ₚ P ∧ a < ∫ z, Q z ∂μ := by
  obtain ⟨s, hs, cont⟩ := continuous_layerable.exhaust hl
  have lim : Tendsto (fun n => ∫ z, s n z ∂μ) atTop (𝓝 (∫ z, P z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence P
      (fun n => (cont n).aestronglyMeasurable) (P.integrable' μ) ?_ (.of_forall hs.pointwise)
    intro n
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg ((s n).nonneg z)]
    exact (hs.below n).le z
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds ha)).exists
  exact ⟨s n, cont n, hs.below n, hn⟩

namespace SepTheory

variable
  {w : ℝ} {i : Intensity G} {reg : Profile G → Prop} {charge : Box → Profile G → EReal}
  {cost : Profile G → EReal} (T : SepTheory w i reg charge cost)
include T

theorem exp_approx (P : Profile G) {ε : ℝ} (hε : 0 < ε)
    : ∃ D : ℝ, ∀ t : ℝ, ∃ Q : Profile G,
      Q.Lsc ∧ reg Q ∧ dist (P.rt (Z.tau t)) Q < ε ∧ cost Q ≤ ↑(D * Real.exp t : ℝ) := by
  obtain ⟨S, hS, hPS⟩ := Profile.dense_continuous.exists_dist_lt P (half_pos hε)
  change Continuous S at hS
  obtain ⟨A, _, hA, hm⟩ := exists_continuous_below (P := S) (μ := kappa G)
    hS.lowerSemicontinuous (sub_lt_self S.mass (half_pos hε))
  obtain ⟨D, hD⟩ := T.interpolate hS.lowerSemicontinuous hA
  refine ⟨D, fun t => ?_⟩
  obtain ⟨Q, hl, h₁, h₂, hr, hc⟩ := hD t
  refine ⟨_, hl.rt _, hr, ?_, hc⟩
  rw [dist_rt]
  refine (dist_triangle P S Q).trans_lt ?_
  rw [dist_eq_mass_sub_of_le h₂]
  change S.mass - ε / 2 < A.mass at hm
  linarith only [hPS, hm, mass_mono h₁.le]

theorem dense_regular : Dense {P : Profile G | P.Lsc ∧ reg P} := by
  refine Metric.dense_iff.mpr fun P ε hε => ?_
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  obtain ⟨Q, hl, hr, h, _⟩ := hD 0
  refine ⟨Q, ?_, hl, hr⟩
  rw [Metric.mem_ball, dist_comm]
  simpa using h

/-- Low translates are cheap (in tape cost plus metric approximation). -/
theorem low (P : Profile G) {ε : ℝ} (hε : 0 < ε)
    : ∀ᶠ n : ℝ in atTop, ∃ Q : Profile G,
        dist (P.rt (Z.tau (-n))) Q < ε ∧ cost Q ≤ ↑ε := by
  obtain ⟨D, hD⟩ := T.exp_approx P hε
  have ht : Tendsto (fun n => D * Real.exp (-n)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D
  filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
  obtain ⟨Q, _, _, h, h'⟩ := hD (-n)
  exact ⟨Q, h, h'.trans (EReal.coe_le_coe_iff.mpr hn)⟩

end SepTheory
end OAI.NumberTheory.BSD.RADCOM.ST
