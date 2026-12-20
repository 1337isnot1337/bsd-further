/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Selector.SheetDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-! Assemble cuts, using a selector. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Selector
open Sheet

variable {C : Sheet} {X Y : C.Ob} {α : Type*}

/-- Assemble by projecting each bundled summand to its sector. -/
def glue [Finite α] (P : Selector X.End α) (U : α → C.Cut) : C.Cut :=
  let := Fintype.ofFinite α
  Finset.univ.sup fun a => (P {a}).arr.map (U a)

theorem glue_eq [Fintype α] (P : Selector X.End α) (U : α → C.Cut) :
    P.glue U = Finset.univ.sup (fun a => (P {a}).arr.map (U a)) := by
  unfold glue
  rw [Subsingleton.elim (Fintype.ofFinite α) (inferInstance : Fintype α)]

theorem sum_event_apply [Fintype α] (P : Selector X.End α) (x : C.El) :
    ∑ b, (P {b}).arr x = X.id x := by
  let eval : X.End →+ C.El :=
    { toFun := fun f => f.arr x
      map_zero' := rfl
      map_add' := fun f g => Arr.add_apply (f.par g) x }
  have h := map_sum eval (fun b => P {b}) Finset.univ
  rw [P.sum_event] at h
  exact h.symm

section
variable [Finite α] (P : Selector X.End α) (U V : α → C.Cut) (a : α)

theorem glue_le_iff (Z : C.Cut) :
    P.glue U ≤ Z ↔ ∀ b, (P {b}).arr.map (U b) ≤ Z := by
  let := Fintype.ofFinite α
  rw [glue_eq, Finset.sup_le_iff]
  simp

theorem stable_glue : P.Stable (P.glue U) := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  exact P.stable_sup (fun _ _ => P.stable_of_le_singleton (P.event_map_le ..))

theorem glue_inf_cut : P.glue U ⊓ P.cut {a} = (P {a}).arr.map (U a) := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  exact P.direct.sup_inf (fun _ => P.event_map_le ..) a

@[simp] theorem event_map_glue : (P {a}).arr.map (P.glue U) = (P {a}).arr.map (U a) := by
  rw [(P.stable_glue U).map_eq, glue_inf_cut]

theorem glue_le_glue_iff :
    P.glue U ≤ P.glue V ↔ ∀ b, (P {b}).arr.map (U b) ≤ (P {b}).arr.map (V b) := by
  let := Fintype.ofFinite α
  rw [glue_eq, glue_eq]
  exact P.direct.sup_le_iff (fun _ => P.event_map_le ..) (fun _ => P.event_map_le ..)

theorem glue_eq_glue_iff :
    P.glue U = P.glue V ↔ ∀ b, (P {b}).arr.map (U b) = (P {b}).arr.map (V b) := by
  simp only [le_antisymm_iff, glue_le_glue_iff, forall_and]

variable {Z Z' : C.Cut}

variable {P} in
theorem Stable.glue_const (h : P.Stable Z) : P.glue (fun _ : α => Z) = Z := by
  let := Fintype.ofFinite α
  rw [glue_eq]
  simp_rw [h.map_eq]
  exact h.recompose

variable {P} in
theorem Stable.eq_iff_map (h : P.Stable Z) (h' : P.Stable Z') :
    Z = Z' ↔ ∀ b, (P {b}).arr.map Z = (P {b}).arr.map Z' := by
  conv => lhs; lhs; rw [← h.glue_const]
  conv => lhs; rhs; rw [← h'.glue_const]
  exact P.glue_eq_glue_iff _ _

@[simp] theorem glue_bot : P.glue (fun _ => ⊥) = ⊥ :=
  P.stable_bot.glue_const

@[simp] theorem glue_full : P.glue (fun _ => X.full) = X.full :=
  P.stable_full.glue_const

variable {P} in
omit [Finite α] in
theorem Stable.map_inf (h : P.Stable Z) (h' : P.Stable Z') (s : Set α) :
    (P s).arr.map (Z ⊓ Z') = (P s).arr.map Z ⊓ (P s).arr.map Z' := by
  rw [(h.inf h').map_eq, h.map_eq, h'.map_eq, inf_inf_inf_comm Z (P.cut s), inf_idem]

variable {U V}

theorem glue_inf (h : ∀ b, P.Stable (U b)) (h' : ∀ b, P.Stable (V b)) :
    P.glue (fun b => U b ⊓ V b) = P.glue U ⊓ P.glue V := by
  rw [(P.stable_glue _).eq_iff_map ((P.stable_glue U).inf (P.stable_glue V))]
  intro b
  rw [event_map_glue, (h b).map_inf (h' b),
      (P.stable_glue U).map_inf (P.stable_glue V), event_map_glue, event_map_glue]

end

section Length
open OAI.NumberTheory.HeckeWeil.AR
variable [C.Length] [Fintype α] (P : Selector X.End α)

theorem len_glue (U : α → C.Cut) :
    len (P.glue U) = ∑ a, len ((P {a}).arr.map (U a)) := by
  rw [glue_eq]
  exact P.direct.len_sup (fun _ => P.event_map_le ..)

end Length

end OAI.NumberTheory.BSD.RADCOM.Selector
