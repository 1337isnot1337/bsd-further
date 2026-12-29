/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.PartitionOfUnity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

namespace Fog

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mul_integrable
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    (f : C_c(X, ℂ))
    {g} (hg : Continuous g)
    : Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul hg).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

/-- Retain source with compact cutoff; extend by zero. -/
theorem extend
    [T2Space X]
    {s K : Set X} (hs : IsOpen s)
    {f : X → ℂ} (hc : ContinuousOn f s)
    (hK : IsCompact K) (hsub : K ⊆ s) (hf : ∀ x ∈ s, f x ≠ 0 → x ∈ K)
    : ∃ g : C_c(X, ℂ), EqOn g f s ∧ tsupport g ⊆ K := by
  have he : Function.support (s.indicator f) ⊆ K := by simpa [subset_def]
  have ht : tsupport (s.indicator f) ⊆ K := closure_minimal he hK.isClosed
  have eq : EqOn (s.indicator f) f s := fun _ hx => indicator_of_mem hx _
  have ct := (hc.congr eq).continuous_of_tsupport_subset hs (ht.trans hsub)
  exact ⟨⟨⟨_, ct⟩, HasCompactSupport.of_support_subset_isCompact hK he⟩, eq, ht⟩

def slice [T2Space Y] (b : C_c(X × Y, ℂ)) (x : X) : C_c(Y, ℂ) := ⟨
  ⟨fun y => b (x, y), by fun_prop⟩,
  HasCompactSupport.of_support_subset_isCompact (b.hasCompactSupport.isCompact.image continuous_snd)
    (fun _ h => ⟨(x, _), subset_tsupport _ h, rfl⟩)
⟩

theorem marginal
    [T2Space X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (b : C_c(X × Y, ℂ))
    : ∃ D : C_c(X, ℂ), (∀ x, D x = ∫ y, b (x,y) ∂μ) ∧ tsupport D ⊆ Prod.fst '' tsupport b := by
  have hk := b.hasCompactSupport.isCompact
  let d x := ∫ y, b (x,y) ∂μ
  have dc : Continuous d :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (hk.image continuous_snd)
      b.continuous.continuousOn
      fun x y _ hy => not_not.mp fun h => hy ⟨(x, y), subset_tsupport _ h, rfl⟩)
  have ds : Function.support d ⊆ Prod.fst '' tsupport b := by
    intro x hx
    by_contra h
    have l (y) : b (x, y) = 0 := not_not.mp fun hy => h ⟨(x, y), subset_tsupport _ hy, rfl⟩
    exact hx (by simp [d, l])
  have k := hk.image continuous_fst
  exact ⟨
    ⟨⟨d, dc⟩, HasCompactSupport.of_support_subset_isCompact k ds⟩,
    fun _ => rfl,
    closure_minimal ds k.isClosed
  ⟩

theorem induction
    [T2Space X] [LocallyCompactSpace X]
    {P : C_c(X, ℂ) → Prop} (zero : P 0) (add : ∀ {f g}, P f → P g → P (f + g))
    (loc : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ f : C_c(X, ℂ), tsupport f ⊆ U → P f)
    (f : C_c(X, ℂ))
    : P f := by
  choose U hU hP using loc
  have hc := f.hasCompactSupport.isCompact
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover (fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩)
  obtain ⟨ρ, sub, _⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hc
    (fun i : s => interior (U i)) (fun _ => isOpen_interior) (locallyFinite_of_finite _)
    (by simpa only [iUnion_subtype] using hs)
  let g (i : s) : C_c(X, ℂ) :=
    ⟨⟨fun x => ρ i x • f x, (ρ i).continuous.smul f.continuous⟩,
      f.hasCompactSupport.smul_left (f := ⇑(ρ i))⟩
  have split : ∑ i, g i = f := by
    ext x
    rw [CompactlySupportedContinuousMap.sum_apply]
    change ∑ i : s, ρ i x • f x = f x
    rw [← Finset.sum_smul, ← finsum_eq_sum_of_fintype]
    by_cases hx : f x = 0
    · rw [hx, smul_zero]
    rw [ρ.sum_eq_one (subset_tsupport _ hx), one_smul]
  rw [← split]
  refine Finset.sum_induction g P (fun _ _ => add) zero fun i _ => hP i (g i) ?_
  exact (tsupport_smul_subset_left (ρ i) f).trans ((sub i).trans interior_subset)

end Fog

end OAI.NumberTheory.RankCircuits.LT.Geo
