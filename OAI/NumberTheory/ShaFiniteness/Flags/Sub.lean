/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.GapSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.CompleteSublattice

/-!
# Closed sublattices

A sublattice containing both endpoints of a rank lattice is complete
iff it is closed. The subtype is again a rank lattice.
-/

@[expose] public section
noncomputable section

open Filter Set OAI.NumberTheory.HeckeWeil.AR Topology

namespace CompleteSublattice

section
variable {L : Type*} [CompleteLattice L] (S : CompleteSublattice L)

theorem sup_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := S.supClosed' hx hy

theorem inf_mem {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := S.infClosed' hx hy

theorem iSup_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨆ i, f i ∈ S :=
  sSupClosed (range_subset_iff.mpr h)

theorem iInf_mem {ι : Sort*} {f : ι → L} (h : ∀ i, f i ∈ S) : ⨅ i, f i ∈ S :=
  sInfClosed (range_subset_iff.mpr h)

instance : InfSet (CompleteSublattice L) where
  sInf t :=
    mk' {x | ∀ s ∈ t, x ∈ s}
      (fun _ h s hs => sSupClosed fun _ hu => h hu s hs)
      (fun _ h s hs => sInfClosed fun _ hu => h hu s hs)

-- These lemmas concern the lattice of sublattices, not the elements of a
-- sublattice of sets as in Mathlib.Order.CompleteLattice.SetLike.
@[simp] lemma Family.mem_sInf {x : L} {t : Set (CompleteSublattice L)} :
    x ∈ sInf t ↔ ∀ s ∈ t, x ∈ s := Iff.rfl

@[simp] lemma Family.mem_iInf {x : L} {ι : Sort*} {f : ι → CompleteSublattice L} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by simp [iInf]

end
end CompleteSublattice

namespace OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

lemma gap_le_dist (x y : L) : gap x y ≤ dist x y := by
  rw [dist_eq_d1]
  exact le_add_of_nonneg_right (gap_nonneg ..)

lemma gap_iSup_le {ι : Type*} (f : ι → L) (x : L) {b : ι → ℝ} {r : ℝ}
    (hb : HasSum b r) (h : ∀ i, gap (f i) x ≤ b i) :
    gap (⨆ i, f i) x ≤ r :=
  le_of_tendsto_of_tendsto' ((tendsto_finsetSup_iSup f).gap tendsto_const_nhds) hb
    (fun s => (gap_sup_sum s f x).trans (Finset.sum_le_sum fun i _ => h i))

end OAI.NumberTheory.ShaFiniteness

namespace CompleteSublattice

open OAI.NumberTheory.ShaFiniteness

variable {L : Type*} [RankLat L]

/-- Constructor from closure under finite operations and limits. -/
def ofClosed
    (s : Set L) (bot : ⊥ ∈ s) (top : ⊤ ∈ s) (sup : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊔ y ∈ s)
    (inf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → x ⊓ y ∈ s) (cl : IsClosed s)
    : CompleteSublattice L where
  carrier := s
  supClosed' _ hx _ hy := sup hx hy
  infClosed' _ hx _ hy := inf hx hy
  sSupClosed' t h := by
    rw [sSup_eq_iSup']
    exact cl.mem_of_tendsto (tendsto_finsetSup_iSup _)
      (.of_forall fun _ =>
        Finset.sup_mem s bot (fun _ hx _ hy => sup hx hy) _ _ fun i _ => h i.property)
  sInfClosed' t h := by
    rw [sInf_eq_iInf']
    exact cl.mem_of_tendsto (tendsto_finsetInf_iInf _)
      (.of_forall fun _ =>
        Finset.inf_mem s top (fun _ hx _ hy => inf hx hy) _ _ fun i _ => h i.property)

lemma isClosed (S : CompleteSublattice L) : IsClosed (S : Set L) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  let y := sInf ((S : Set L) ∩ Ici x)
  suffices y = x from this ▸ (show y ∈ S from sInfClosed inter_subset_left)
  refine le_antisymm (le_of_gap ?_) (le_sInf fun _ h => h.2)
  by_contra! pos
  obtain ⟨ε, hε, hlt⟩ := exists_between pos
  have sum : HasSum (fun n : ℕ => ε / 2 / 2 ^ n) ε := hasSum_geometric_two' _
  choose f fm fd using fun n : ℕ => Metric.mem_closure_iff.mp hx (ε / 2 / 2 ^ n) (by positivity)
  -- The join dominates x since each error bounds its gap from x.
  have lo : x ≤ ⨆ i, f i := le_of_gap <|
    ge_of_tendsto' sum.summable.tendsto_atTop_zero fun i =>
      (gap_anti_right _ (le_iSup f i)).trans ((gap_le_dist ..).trans (fd i).le)
  have hi : y ≤ ⨆ i, f i := sInf_le ⟨S.iSup_mem fm, lo⟩
  exact hlt.not_ge ((gap_mono_left hi x).trans
    (gap_iSup_le f x sum fun i => (gap_le_dist ..).trans ((dist_comm ..).trans_le (fd i).le)))

variable (S : CompleteSublattice L)

instance : ValLat S where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat S where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  complete := S.isClosed.completeSpace_coe

end CompleteSublattice
