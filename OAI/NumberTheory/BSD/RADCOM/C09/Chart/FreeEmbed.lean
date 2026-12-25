/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnBox
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Induced
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Embedding into the free chart

`Columns.isom_columnBox`, `Columns.free_isom_columnBox`:
the global arrow defining the column box is an isometry between
the base frame and the box base.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet}

namespace Law

variable {S : Shell G}
  {c : Chart S ℝ} (hc : c.Law)
  {A B : S.F} {X : G.Cut} {f : G.Arr}
include hc

/-- A lawful chart is induced by its free chart along `S.embed`. -/
theorem embed_induced : c.Induced c.free S.embed where
  ok := FreeTheory.embed_ok hc
  eta _ := rfl
  same A := (FreeTheory.embed_same hc A).symm
  plus := S.embed_plus

theorem embed_reg : c.free.Reg (S.embed A) X ↔ c.Reg A X := hc.embed_induced.reg.symm

theorem embed_deg (h : c.Reg A X) : c.free.deg (S.embed A) X = c.deg A X :=
  (hc.embed_induced.deg h).symm

theorem embed_d (a : S.Ok A) : c.free.d (S.embed A) = c.d A :=
  (hc.embed_induced.d (FreeTheory.law hc) a).symm

theorem embed_rational :
    c.free.Rational (S.embed A) (S.embed B) f ↔ c.Rational A B f :=
  hc.embed_induced.rational.symm

theorem embed_pole (h : c.Rational A B f) :
    c.free.pole (S.embed A) (S.embed B) f = c.pole A B f :=
  (hc.embed_induced.pole (FreeTheory.law hc) h).symm

theorem embed_integral :
    c.free.Integral (S.embed A) (S.embed B) f ↔ c.Integral A B f :=
  (hc.embed_induced.integral (FreeTheory.law hc)).symm

theorem embed_tight :
    c.free.Tight (S.embed A) (S.embed B) f ↔ c.Tight A B f :=
  (hc.embed_induced.tight (FreeTheory.law hc)).symm

theorem embed_isom :
    c.free.Isom (S.embed A) (S.embed B) f ↔ c.Isom A B f :=
  ⟨fun h => ⟨hc.embed_tight.mp h.toTight, h.iso⟩,
   fun h => ⟨hc.embed_tight.mpr h.toTight, h.iso⟩⟩

theorem embed_stable {ι : Type*} [Finite ι] {t : G.Stack ι} {a : ι → S.F} :
    c.free.Stable t (fun i => S.embed (a i)) (S.embed A) ↔ c.Stable t a A := by
  constructor
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mpr h.ok, h.total,
      fun i => hc.embed_integral.mp (h.inc i),
      fun i => hc.embed_integral.mp (h.pr i)⟩
  · intro h
    exact ⟨(FreeTheory.embed_ok hc).mp h.ok, h.total,
      fun i => hc.embed_integral.mpr (h.inc i),
      fun i => hc.embed_integral.mpr (h.pr i)⟩

end Law

namespace Columns

variable [G.Tensor] {X Y Z : G.Ob} {f : G.Arr}
  {c : Chart Z.columnShell ℝ} (h : c.Columns) (hc : c.Law)
  (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)
include h hc

theorem isom_columnBox :
    c.Isom Z.oneCol ((columnBox hf hi).box X.oneCol Y.oneCol) f := by
  have i := h.inc ((X.oneCol.tensor Y.oneCol).repart hf hi) ((), ())
  have p := h.pr ((X.oneCol.tensor Y.oneCol).repart hf hi) ((), ())
  rw [Ob.Col.inc_repart, Ob.Col.inc_tensor, Ob.oneCol_inc, Ob.oneCol_inc, ← Ob.id_mul,
    Arr.id_comp hf.tgt] at i
  rwₒ [Ob.Col.pr_repart, Ob.Col.pr_tensor, Ob.oneCol_pr, Ob.oneCol_pr, ← Ob.id_mul,
    Arr.comp_id] at p
  exact i.isom hc hi (p.d_le hc hi.inv)

theorem free_isom_columnBox :
    c.free.Isom (Z.columnShell.embed Z.oneCol)
      ((columnBox hf hi).freeBox
        (X.columnShell.embed X.oneCol) (Y.columnShell.embed Y.oneCol)) f := by
  rw [← Shell.Box.embed_box, hc.embed_isom]
  exact h.isom_columnBox hc hf hi

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart
