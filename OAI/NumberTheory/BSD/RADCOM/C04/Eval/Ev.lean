/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization

/-!
# Evaluations of a place
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Coh.Place

variable {W : Coh} [W.Strict] (v : W.Place)

open Evaluation.Space

/-- The compact space of evaluations. -/
def Ev : Type 1 := Ω v

instance : TopologicalSpace v.Ev := inferInstanceAs (TopologicalSpace (Ω v))
instance : CompactSpace v.Ev := compact v
instance : MeasurableSpace v.Ev := inferInstanceAs (MeasurableSpace (Ω v))
instance : BorelSpace v.Ev := inferInstanceAs (BorelSpace (Ω v))

/-- The law on evaluations. -/
def law : Measure v.Ev := prob v

instance : IsProbabilityMeasure v.law := inferInstanceAs (IsProbabilityMeasure (prob v))
instance : v.law.Regular := inferInstanceAs (prob v).Regular
instance : v.law.IsOpenPosMeasure := inferInstanceAs (prob v).IsOpenPosMeasure
instance : Nonempty v.Ev := nonempty_of_isProbabilityMeasure v.law

/-- Evaluated length of local cuts and objects. -/
def Ev.len {v : W.Place} (ω : v.Ev) : W.C.LocLen := length ω

theorem continuous_len (U) : Continuous fun ω : v.Ev => ω.len U := continuous_length v U

theorem integral_len {X U} (hx : v.Local X) (hu : U ≤ X.full)
    : (∫ ω, ω.len U ∂v.law) = W.charge U / v.weight :=
  average_length hx hu

namespace Ev
variable {v} (ω : v.Ev)

@[simp]
theorem local_full_iff {X : W.C.Ob} : ω.len.Local X.full ↔ v.Local X :=
  (show Ω v from ω).val.state.loc_local_iff

theorem local_full {X} (h : v.Local X) : ω.len.Local X.full := ω.local_full_iff.mpr h

theorem len_tape {h} (hh : 0 ≤ h) : ω.len.obj (v.tape h) = h := (point ω).tape hh

theorem len_bundle_mul {A X} (ha : W.Bundle A) (hx : v.Local X)
    : ω.len.obj (A * X) = W.r A * ω.len.obj X :=
  (point ω).bundle ha hx

theorem len_mul_pos
    {X Y} (hx : v.Local X) (hy : v.Local Y) (px : 0 < ω.len.obj X) (py : 0 < ω.len.obj Y)
    : 0 < ω.len.obj (X * Y) :=
  length_mul_pos ω hx hy px py

theorem crosses : v.Crosses ω.len.obj := (point ω).cross

theorem len_spec {h A X} (hh : 0 ≤ h) (hx : v.Dom A X)
    : ω.len (v.spec h A X) = h * OAI.NumberTheory.HeckeWeil.AR.len X :=
  spec_length ω hh hx

theorem len_spec_mul
    {h A X B U} (hh : 0 ≤ h) (hx : v.Dom A X) (hb : W.Bundle B) (hu : U ≤ (v.red h B).full)
    : ω.len (v.spec h A X * U) = OAI.NumberTheory.HeckeWeil.AR.len X * ω.len U :=
  spec_length_mul ω hh hx hb hu

end Ev
end Coh.Place

namespace Coh.Map.Places

variable
  {W V : Coh} [W.Strict] [V.Strict]
  {F : W.Map V} {v : W.Place} {w : V.Place} (h : F.Places v w)

open Coh.Place.Evaluation.Space

/-- Restriction of evaluations. -/
def eval : w.Ev → v.Ev := restrict h

theorem continuous_eval : Continuous h.eval := continuous_restrict h
theorem measurable_eval : Measurable h.eval := h.continuous_eval.measurable
theorem map_eval : w.law.map h.eval = v.law := map_restrict h

theorem len_eval (ω : w.Ev) {X U} (hx : v.Local X) (hu : U ≤ X.full)
    : (h.eval ω).len U = ω.len (F.c.cut U) :=
  let _ := hx -- Keep the named argument for callers. Restriction only needs the bound.
  length_restrict h ω hu

include h in
theorem exists_eval
    : ∃ f : w.Ev → v.Ev,
      Continuous f ∧ w.law.map f = v.law ∧ Function.Surjective f
        ∧ ∀ ω ⦃X U⦄, v.Local X → U ≤ X.full → (f ω).len U = ω.len (F.c.cut U) :=
  ⟨h.eval, h.continuous_eval, h.map_eval, surjective_restrict h, fun ω _ _ hx hu => h.len_eval ω hx hu⟩

end Coh.Map.Places
end OAI.NumberTheory.BSD.RADCOM
