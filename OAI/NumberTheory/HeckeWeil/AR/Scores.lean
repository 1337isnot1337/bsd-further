/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Flat
public import OAI.NumberTheory.HeckeWeil.AR.CutProof
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set MeasureTheory Filter
open scoped ENNReal

/-- A distributive sublattice of the rank lattice. -/
structure Patch {L : Type*} [RankLat L] (D : Set L) : Prop where
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  inf_mem {x y} : x ∈ D → y ∈ D → x ⊓ y ∈ D
  sup_mem {x y} : x ∈ D → y ∈ D → x ⊔ y ∈ D
  distrib {x y z} : x ∈ D → y ∈ D → z ∈ D → x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

variable {X : Type*} [Flags X]

/-- Flags taking values in D. -/
def supported (D : Set (Obj X)) : Set X := {x | ∀ t, cut x t ∈ D}

section
variable {S : Set X} {x : X}

lemma MaxFlat.patch (h : MaxFlat S) : Patch {U | ind U ∈ S} where
  bot_mem := show ind (⊥ : Obj X) ∈ S from ind_bot (X := X) ▸ h.flat.zero_mem
  top_mem := show ind (⊤ : Obj X) ∈ S from ind_top (X := X) ▸ h.anchor_mem 1
  inf_mem hu hv := by
    simp only [mem_ofPred_eq, ind_inf]
    exact h.inf_mem hu hv
  sup_mem hu hv := by
    simp only [mem_ofPred_eq, ind_sup]
    exact h.sup_mem hu hv
  distrib hu hv hw := by
    apply ind_inj.mp
    simp only [ind_inf, ind_sup]
    exact h.distrib hu hv hw

lemma MaxFlat.cut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  h.closed.mem_of_tendsto (tendsto_clip_cut x t) (.of_forall fun _ =>
    h.sup_mem (h.inf_mem (h.shift_mem (h.flat.dil_mem hx _) _) (h.anchor_mem _))
      (h.anchor_mem _))

end

/-- The event observed for object U (when its indicator belongs to the flat in use). -/
def seen (U : Obj X) : Set (X → ℝ) := {ω | ω (ind U) = 1}

lemma measurableSet_seen (U : Obj X) : MeasurableSet (seen U) :=
  (show Measurable (fun ω : X → ℝ => ω (ind U)) by fun_prop)
    (measurableSet_singleton (1 : ℝ))

/-- Cut events for the joint scores on a maximal flat at a nonnegative scale.
The arithmetic and moment identities follow from these events in `TileScore`. -/
structure ScoreLaw (S : Set X) (μ : Measure (X → ℝ)) (c : ℝ := 1) : Prop where
  maximal : MaxFlat S
  finite : IsFiniteMeasure μ
  nonneg : 0 ≤ c
  measure_seen {U} : ind U ∈ S → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ S → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : ind U ∈ S → ind V ∈ S → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)

/-- Layer integrand for evaluating a function of an object. -/
def layer {X : Type*} [Flags X] (g : Obj X → ℝ) (x : X) (t : ℝ) : ℝ :=
  g (cut x t) - if t ≤ 0 then g ⊤ else 0

end OAI.NumberTheory.HeckeWeil.AR
