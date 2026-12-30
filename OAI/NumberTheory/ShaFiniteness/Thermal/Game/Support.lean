/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Basic
public import OAI.NumberTheory.ShaFiniteness.Flags.LivesProj
import Mathlib.Order.Zorn

/-!
## Existence and projection of minimizers

For a continuous submodular cost on a rank lattice, take the supremum
of the cuts in the interval that can be joined to any other cut in
the interval without increasing its cost.

Projection: when the objective is built from negative pairings with
flags living on a complete sublattice D, the minimizer may be taken
in D as well, by projecting an indicator to the flag cone over D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter Set Topology

section
variable {p : Param} {L : Type*} [RankLat L]

/-- Each member of a closed set of cuts lies above a minimal member.
Every nonempty chain converges to its infimum along the reverse order. -/
private lemma exists_minimal_cut {s : Set L} (hs : IsClosed s) {x : L} (hx : x ∈ s) :
    ∃ y, y ≤ x ∧ Minimal (· ∈ s) y := by
  refine zorn_ge_nonempty₀ s (fun c hcs hchain z hz => ?_) x hx
  have : Nonempty ↥c := ⟨⟨z, hz⟩⟩
  have : IsCodirectedOrder ↥c := ⟨hchain.directedOn.directed_val⟩
  have lim := InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ (isGLB_sInf c)
  exact ⟨sInf c, hs.mem_of_tendsto lim (.of_forall fun a => hcs a.2), fun _ ha => sInf_le ha⟩

lemma Submod.exists_min {f : L → ℝ} (hf : Submod f) (hc : Continuous f) (I : Seg L) :
    ∃ x ∈ I, ∀ y ∈ I, f x ≤ f y := by
  let S : Set L := {x ∈ I | ∀ y ∈ I, f (x ⊔ y) ≤ f y}
  -- Joining two such cuts preserves the property.
  have first : I.fst ∈ S := ⟨I.fst_mem, fun y hy => by rw [sup_eq_right.mpr hy.1]⟩
  have : Nonempty ↥S := ⟨⟨_, first⟩⟩
  have : IsDirectedOrder ↥S := by
    apply DirectedOn.isDirectedOrder
    apply directedOn_of_sup_mem
    intro x y hx hy
    refine ⟨I.sup_mem hx.1 hy.1, ?_⟩
    intro z hz
    rw [sup_assoc]
    exact (hx.2 _ (I.sup_mem hy.1 hz)).trans (hy.2 z hz)
  have lim := SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_sSup S)
  have hI : IsClosed (I : Set L) := isClosed_Icc
  refine ⟨sSup S, hI.mem_of_tendsto lim (.of_forall fun x => x.2.1), ?_⟩
  intro y hy
  -- A minimal cut in the sublevel of y belongs to S by submodularity.
  have closed : IsClosed {x ∈ I | f x ≤ f y} :=
    hI.inter (isClosed_le hc continuous_const)
  obtain ⟨x, -, ⟨hx, hxy⟩, minimal⟩ := exists_minimal_cut closed (x := y) ⟨hy, le_rfl⟩
  have good : x ∈ S := by
    refine ⟨hx, fun z hz => ?_⟩
    have h : f x ≤ f (x ⊓ z) := by
      by_contra! lt
      have le : x ≤ x ⊓ z := minimal ⟨I.inf_mem hx hz, lt.le.trans hxy⟩ inf_le_left
      exact lt.ne (congrArg f (le_antisymm inf_le_left le))
    linear_combination hf x z + h
  -- Above x in S, every cost is at most f x. Pass this bound to the supremum.
  apply le_of_tendsto ((hc.tendsto _).comp lim)
  filter_upwards [eventually_ge_atTop (⟨x, good⟩ : S)] with z hz
  have bound := z.2.2 x hx
  rw [sup_eq_left.mpr (show x ≤ z.val from hz)] at bound
  exact bound.trans hxy

lemma Game.exists_opt (g : Game p L) (I : Seg L) (z : ℝ) (hc : Continuous (g.obj z)) :
    ∃ x, g.Opt I z x := by
  obtain ⟨x, hx, h⟩ := Submod.exists_min (g.obj_sub z) hc I
  exact ⟨x, hx, fun hy => h _ hy⟩

end

section

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L] (D : CompleteSublattice L)

/-- Level projection of a cut. -/
def projCut (x : L) (t : ℝ) : L := cut (livesProj D (indic x)) t

lemma projCut_mem {I : Seg L} (ha : I.fst ∈ D) (hb : I.snd ∈ D)
    {x : L} (hx : x ∈ I) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    projCut D x t ∈ I := by
  have l := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.1)) t
  have r := cut_mono (livesProj_mono (X := F L) D (ind_mono hx.2)) t
  rw [livesProj_fixed _ (lives_indic.mpr ha), cut_ind_of_mem _ ht.1 ht.2] at l
  rw [livesProj_fixed _ (lives_indic.mpr hb), cut_ind_of_mem _ ht.1 ht.2] at r
  exact ⟨l,r⟩

/-- Test costs do not increase on average upon level projection. -/
structure ProjectsCost (f : L → ℝ) : Prop where
  cont : Continuous f
  int (x : L) : IntegrableOn (fun t => f (projCut D x t)) (Ioc 0 1)
  le (x : L) : (∫ t in Ioc (0 : ℝ) 1, f (projCut D x t)) ≤ f x

lemma projectsCost_pair {y : F L} (hy : Lives D y) :
    ProjectsCost D (fun x => -pair (indic x) y) := by
  let p (x : L) := livesProj D (indic x)
  have e (x : L) :
      layer (fun U => pair (ind U) y) (p x) =
        (Ioc 0 1).indicator (fun t => pair (indic (projCut D x t)) y) := by
    have hl := livesProj_mono (X := F L) D (inCap_ind x).1
    have hr := livesProj_mono (X := F L) D (inCap_ind x).2
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 0)] at hl
    rw [livesProj_fixed (X := F L) D (lives_anchor (X := F L) D 1)] at hr
    have cap : InCap 0 1 (p x) := ⟨hl, hr⟩
    ext t
    unfold layer
    split
    · rename_i ht
      rw [cap.cut_top ht, sub_self, indicator_of_notMem (fun h => ht.not_gt h.1)]
    · rename_i ht
      rw [sub_zero]
      rcases le_or_gt t 1 with h|h
      · rw [indicator_of_mem (show t ∈ Ioc 0 1 from ⟨not_le.mp ht, h⟩)]
        rfl
      · rw [cap.cut_bot h, indicator_of_notMem (fun hh => h.not_ge hh.2)]
        simp
  constructor
  · exact ((continuous_ind (X := F L)).pair continuous_const).neg
  · intro x
    have h := integrable_layer_pair (p x) y
    rw [e, integrable_indicator_iff measurableSet_Ioc] at h
    exact h.neg
  · intro x
    rw [integral_neg, ← integral_indicator measurableSet_Ioc, ← e, integral_layer_pair]
    exact neg_le_neg (livesProj_pair (X := F L) D (indic x) hy)

variable {D} {f g : L → ℝ}

lemma ProjectsCost.add (hf : ProjectsCost D f) (hg : ProjectsCost D g) :
    ProjectsCost D (fun x => f x + g x) := by
  refine ⟨hf.cont.add hg.cont, fun x => (hf.int x).add (hg.int x), fun x => ?_⟩
  rw [integral_add (hf.int x) (hg.int x)]
  exact add_le_add (hf.le x) (hg.le x)

lemma ProjectsCost.mul (hf : ProjectsCost D f) {c : ℝ} (hc : 0 ≤ c) :
    ProjectsCost D (fun x => c * f x) := by
  refine ⟨continuous_const.mul hf.cont, fun x => (hf.int x).const_mul c, fun x => ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.le x) hc

open scoped BigOperators

lemma projectsCost_avg {ι : Type*} [Fintype ι] {f : ι → L → ℝ}
    (h : ∀ i, ProjectsCost D (f i)) : ProjectsCost D (fun x => 𝔼 i, f i x) := by
  simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine ProjectsCost.mul ?_ (by positivity)
  constructor
  · exact continuous_finsetSum _ (fun i _ => (h i).cont)
  · exact fun x => integrable_finsetSum _ (fun i _ => (h i).int x)
  · intro x
    rw [integral_finsetSum _ (fun i _ => (h i).int x)]
    exact Finset.sum_le_sum (fun i _ => (h i).le x)

lemma Game.exists_opt_mem {p : Param} (g : Game p L) (I : Seg L) (z : ℝ)
    (hp : ProjectsCost D (g.obj z)) (ha : I.fst ∈ D) (hb : I.snd ∈ D) :
    ∃ x ∈ D, g.Opt I z x := by
  obtain ⟨x, hx⟩ := g.exists_opt I z hp.cont
  obtain ⟨t, ht, h⟩ := exists_le_setAverage (by simp) (by simp) (hp.int x)
  simp [setAverage_eq] at h
  exact ⟨projCut D x t, livesProj_lives D (indic x) t, projCut_mem D ha hb hx.mem ht,
    fun hy => h.trans ((hp.le x).trans (hx.le hy))⟩

end

end OAI.NumberTheory.ShaFiniteness.Thermal
