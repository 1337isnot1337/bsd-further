/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Diagram.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sym

/-!
# Applying functors to diagrams

`hx.map F` transports validity.
`hf.map F hx hy` transports morphisms (total F).
`hu.image F hx` transports stable cuts (total PP F).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C D : Sheet} {N : Net} (F : C.Map D) {X Y : C.Table N}
    {f : N.V → C.Arr} {U : N.V → C.Cut}

namespace Table

theorem Valid.map (hx : X.Valid) : (F.table X).Valid :=
  fun e => F.arr_on (hx e)

theorem IsHom.mapOn (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid)
    (dx : ∀ i, F.Dom (X.obj i)) (dy : ∀ i, F.Dom (Y.obj i)) :
    (F.table X).IsHom (F.table Y) fun i => F.arr (f i) where
  on i := F.arr_on (hf.on i)
  comm e := by
    have := hf.on
    rwₒ [F.arr_table, F.arr_table, ← F.arr_comp, ← F.arr_comp, hf.comm]

theorem IsHom.map [F.Total] (hf : X.IsHom Y f) (hx : X.Valid) (hy : Y.Valid) :
    (F.table X).IsHom (F.table Y) fun i => F.arr (f i) :=
  hf.mapOn F hx hy (fun _ => F.dom_all _) (fun _ => F.dom_all _)

end Table

namespace Map

theorem table_zero [F.StrictAdd] : F.table (0 : C.Table N) = 0 := by
  apply Table.ext_obj
  · intro; exact F.ob_zero
  · intro; rw [arr_table, Table.arr_zero, Table.arr_zero, F.arr_id F.dom_zero, F.ob_zero]

theorem table_plus [F.StrictAdd] [F.Total] (X Y : C.Table N) :
    F.table (X ⊞ Y) = F.table X ⊞ F.table Y := by
  apply Table.ext_obj
  · intro; exact F.ob_plus (F.dom_all _) (F.dom_all _)
  · intro; exact F.arr_plus (by wt) (by wt) (by wt) (by wt)

theorem isHom_of_table [F.Faithful] [F.Total] (hx : X.Valid) (hy : Y.Valid)
    (on : ∀ i, f i :ₒ X.obj i ⟶ Y.obj i)
    (h : (F.table X).IsHom (F.table Y) fun i => F.arr (f i)) :
    X.IsHom Y f where
  on := on
  comm e := by
    refine Faithful.inj (F := F) (by wt) (by wt) (by wt) ?_
    rwₒ [F.arr_comp, F.arr_comp]
    exact h.comm e

theorem exists_isHom [F.Full] [F.Faithful] [F.Total] (hx : X.Valid) (hy : Y.Valid)
    {g} (h : (F.table X).IsHom (F.table Y) g) :
    ∃ f, X.IsHom Y f ∧ ∀ i, F.arr (f i) = g i := by
  choose f hf e using fun i => Full.surj _ _ (F.dom_all _) (F.dom_all _) _ (h.on i)
  exact ⟨f, F.isHom_of_table hx hy hf (by simp only [e]; exact h), e⟩

section
variable [C.Tensor] [D.Tensor] [F.Sym] [F.Total]

variable [F.StrictMul]

private theorem ob_prod (A B : C.Ob) : F.ob (A * B) = F.ob A * F.ob B :=
  (F.splits.split_on A B).src.symm.trans
    (congrArg Arr.src (StrictMul.split_id A B (F.dom_all _) (by wt)))

private theorem arr_prod (a b : C.Arr) : F.arr (a * b) = F.arr a * F.arr b := by
  have h : F.arr a * F.arr b ⊚ F.split a.src b.src =
      F.split a.tgt b.tgt ⊚ F.arr (a * b) :=
    Sym.natural _ _ (by wt) (by wt) (by wt) (by wt)
  rwₒ [StrictMul.split_id, Arr.comp_id, StrictMul.split_id, ← ob_prod, Arr.id_comp] at h
  exact h.symm

theorem table_right (X : C.Table N) (A : C.Ob) :
    F.table (X.right A) = (F.table X).right (F.ob A) := by
  apply Table.ext_obj
  · intro; exact ob_prod ..
  · intro; rwₒ [arr_table, Table.arr_right, Table.arr_right, arr_prod, arr_table, F.arr_id]

end
end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
