/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPullback
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireTests
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build

/-!
# Charges on simulations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr

namespace Wires
variable {C : Sheet}

/-- Rank-nullity for wires implies rank-nullity in the whole sheet. -/
theorem nullity
    (w : Wires C) (e : C.Ob → C.Cut → ℝ)
    (wire
      : ∀ f, w.Has f → ∀ U, U ≤ f.src.full → e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U)
    (f : C.Arr) (U : C.Cut) (hu : U ≤ f.src.full)
    : e f.tgt (f.map U) + e f.src (U ⊓ f.ker) = e f.src U := by
  obtain ⟨V, a, b, wa, wb, h⟩ := w.exists_cover f
  let L := V ⊓ a.comap U
  have sub : L ≤ V := inf_le_left
  have le := sub.trans h.full
  have image : a.map L = U := by
    unfold L
    rw [map_inf_comap, h.surj, inf_eq_right.mpr hu]
  -- Restricting a from L to L ⊓ b.ker leaves its kernel unchanged.
  have kernel : L ⊓ b.ker ⊓ a.ker = L ⊓ a.ker := by
    rw [inf_right_comm]
    exact inf_eq_left.mpr ((inf_le_inf sub le_rfl).trans h.ker)
  rw [← image, h.map_eq sub, Arr.ker, ← h.map_inf_comap sub, comap_bot, ← h.src, ← h.tgt]
  apply add_right_cancel (b := e a.src (L ⊓ a.ker))
  rw [wire a wa L le, add_assoc, ← kernel, wire a wa _ (inf_le_left.trans le), h.mid,
    wire b wb L (h.mid ▸ le)]

end Wires

namespace Seed
section
universe u v w
variable
  {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut} {C D : Sheet} (F : Display s C)

/-- A (not necessarily positive) valuation with rank-nullity. -/
structure Value (s : Seed P Cut) where
  val {A} : Cut A → ℝ
  modular {A} (x y : Cut A) : val (x ⊓ y) + val (x ⊔ y) = val x + val y
  nullity {A B} (f : Hom A B) (x : Cut A) : val (s.map f x) + val (x ⊓ s.comap f ⊥) = val x

/-- The two projection tests supply both laws of a real-valued seed valuation. -/
def Value.ofProjections (d : ∀ {A}, Cut A → ℝ) (tests : s.ProjectionNullity d) : s.Value where
  val := d
  modular := ((s.value_iff_projections d).mpr tests).1
  nullity := ((s.value_iff_projections d).mpr tests).2

namespace Display.Simulation
variable {F} (h : F.Simulation) (v : s.Value)

include h

theorem exists_charge : ∃ q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = v.val x := by
  let e (X : C.Ob) (U : C.Cut) := v.val (h.back (h.label X) U)
  have cut {A} (x : Cut A) : e (F.obj A) (F.cut x) = v.val x := by
    unfold e; rw [label_obj, ExactCopy.back_cut]
  refine ⟨Charge.ofFiber e ?_ ?_, fun _ x => (Charge.ofFiber_eval (F.cut_full x)).trans (cut x)⟩
  · intro X U V hu hv
    obtain ⟨A, rfl⟩ := h.obj_bij.2 X
    obtain ⟨x, rfl⟩ := h.cut_surj hu
    obtain ⟨y, rfl⟩ := h.cut_surj hv
    rw [← F.cut_inf, ← F.cut_sup, cut, cut, cut, cut, v.modular]
  · apply h.wires.nullity
    rintro _ ⟨A, B, f, rfl⟩ U hu
    rw [F.src_arr] at hu
    obtain ⟨x, rfl⟩ := h.cut_surj hu
    rw [F.src_arr, F.tgt_arr, ← F.cut_map, F.ker_arr, ← F.cut_inf, cut, cut, cut, v.nullity]

/-- A prescribed dimension extends uniquely to the simulated sheet exactly when
it satisfies rank-nullity on both projections. No positivity is required. -/
theorem exists_unique_charge_iff_projections (d : ∀ {A}, Cut A → ℝ) :
    (∃! q : C.Charge, ∀ A (x : Cut A), q (F.cut x) = d x) ↔ s.ProjectionNullity d := by
  constructor
  · rintro ⟨q, hq, _⟩
    have wire {A B} (f : Hom A B) (x : Cut A) :
        d (s.map f x) + d (x ⊓ s.comap f ⊥) = d x := by
      rw [← hq, ← hq, ← hq, F.cut_map, F.cut_inf, ← F.ker_arr]
      apply q.map
      rw [F.src_arr]
      exact F.cut_full x
    exact ⟨fun A B => wire (P.fst A B), fun A B => wire (P.snd A B)⟩
  · intro tests
    obtain ⟨q, hq⟩ := h.exists_charge (Value.ofProjections d tests)
    refine ⟨q, hq, ?_⟩
    intro r hr
    apply Charge.ext_fiber
    intro X U hu
    obtain ⟨A, rfl⟩ := h.obj_bij.2 X
    obtain ⟨x, rfl⟩ := h.cut_surj hu
    exact (hr A x).trans (hq A x).symm

open OAI.NumberTheory.HeckeWeil.AR

theorem exists_length (strict : ∀ A, StrictMono (v.val (A := A)))
    : ∃ _ : C.Length, C.Ranked ∧ ∀ A (x : Cut A), len (F.cut x) = v.val x := by
  obtain ⟨q, hq⟩ := h.exists_charge v
  have sq : StrictMono q := by
    apply q.strict_of_fiber
    intro X U V lt hv
    obtain ⟨A, rfl⟩ := h.obj_bij.2 X
    obtain ⟨x, rfl⟩ := h.cut_surj (lt.le.trans hv)
    obtain ⟨y, rfl⟩ := h.cut_surj hv
    rw [lt_iff_le_not_ge, h.cut_le, h.cut_le, ← lt_iff_le_not_ge] at lt
    rw [hq, hq]
    exact strict A lt
  let l : C.Length := { toCharge := q, mono := sq.monotone }
  exact ⟨l, ⟨sq⟩, hq⟩

end Display.Simulation
end

open OAI.NumberTheory.HeckeWeil.AR

/-- Strictness supplies kernel excision and makes the extending charge a rank.
The simulation also preserves the specified zero object and intersections. -/
theorem exists_ranked_simulation
    {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
    {P : Preadd O Hom} {Cut : O → Type 1} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
    (s : Seed P Cut) (d : ∀ {A}, Cut A → ℝ) (tests : s.ProjectionNullity d)
    (strict : ∀ A, StrictMono (@d A)) (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (_ : C.Length) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection ∧ C.Ranked ∧
      ∀ A (x : Cut A), len (F.cut x) = d x := by
  let v := Value.ofProjections d tests
  have pb := s.weakPB_of_rank d strict v.nullity
  obtain ⟨C, F, h, zero, inter⟩ := pb.exists_simulation Z hz
  obtain ⟨l, ranked, eval⟩ := h.exists_length v strict
  exact ⟨C, l, F, h, zero, inter, ranked, eval⟩

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
