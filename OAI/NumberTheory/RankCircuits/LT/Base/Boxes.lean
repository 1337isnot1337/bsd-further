/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Units

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Ade
variable {K : Type} [Field K] [NumberField K]

lemma ripU : Rip (fun r => ⇑(getU (K:=K) r)) (fun r => B.intU K r) := ⟨tendstoU⟩

lemma ripU_place : Rip (fun v : Place K => ⇑v.readU) (fun v => v.intU) := ⟨tendstoU_place⟩

lemma nhdsU {x : (Ade K)ˣ} {s : Set (Ade K)ˣ} :
    s ∈ 𝓝 x ↔ ∃ u : ∀ r, Set (B K r)ˣ,
        (∀ r, IsOpen (u r)) ∧ (∀ r, getU r x ∈ u r) ∧
        (∀ᶠ r in cofinite, u r = B.intU K r) ∧
        {x | ∀ r, getU r x ∈ u r} ⊆ s := by
  refine ⟨ripU.refine_box (Eventually.of_forall fun _ => B.intU_open), ?_⟩
  rintro ⟨u,ho,hx,he,h⟩
  exact mem_of_superset (ripU.box_mem (fun r => (ho r).mem_nhds (hx r))
    (he.mono fun _ e => e.ge)) h
