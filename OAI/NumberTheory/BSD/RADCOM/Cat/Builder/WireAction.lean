/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WireTests
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Wire actions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
namespace Wires
variable {C D : Sheet} (w : Wires C)
variable {f g a b : C.Arr} {U V : C.Cut} {X Y Z : C.Ob}

namespace Action
variable {w} (A : w.Action D)

theorem src_arr (wf : w.Has f) : (A.arr f).src = A.ob f.src := (A.laws.arr_on wf).src

theorem tgt_arr (wf : w.Has f) : (A.arr f).tgt = A.ob f.tgt := (A.laws.arr_on wf).tgt

theorem arr_par (p : f.Par g) (wf : w.Has f) (wg : w.Has g) : (A.arr f).Par (A.arr g) := by
  constructor
  · rw [A.src_arr wf, A.src_arr wg, p.src]
  · rw [A.tgt_arr wf, A.tgt_arr wg, p.tgt]

theorem cut_mono (h : U ≤ V) (hv : V ≤ X.full) : A.cut X U ≤ A.cut X V :=
  inf_eq_left.mp (by rw [← A.laws.cut_inf (h.trans hv) hv, inf_eq_left.mpr h])

theorem cut_le (hu : U ≤ X.full) : A.cut X U ≤ (A.ob X).full :=
  (A.cut_mono hu le_rfl).trans (A.laws.cut_full _).le

theorem cut_le_src (wf : w.Has f) (hu : U ≤ f.src.full) : A.cut f.src U ≤ (A.arr f).src.full := by
  rw [A.src_arr wf]; exact A.cut_le hu

theorem cut_ker (wf : w.Has f) : A.cut f.src f.ker = (A.arr f).ker := by
  rw [Arr.ker, A.laws.cut_comap wf bot_le, A.laws.cut_bot]; rfl

/-- Preservation of the coverage condition. -/
theorem surj (wf : w.Has f) (hu : U ≤ f.src.full) (hs : f.map U = f.tgt.full)
    : (A.arr f).map (A.cut f.src U) = (A.arr f).tgt.full := by
  rw [← A.laws.cut_map wf hu, hs, A.laws.cut_full, A.tgt_arr wf]

/-- Tests still have a unique solution after transport. -/
theorem exists_cover (wa : w.Has a) (wb : w.Has b) (h : Cover f U a b)
    : ∃ g, Cover g (A.cut a.src U) (A.arr a) (A.arr b) := by
  apply Cover.exists_of_ker _ (A.cut_le_src wa h.full) (A.surj wa h.full (by rw [h.surj, h.src]))
  · rw [← A.cut_ker wa, ← A.laws.cut_inf h.full a.ker_le_full, ← A.cut_ker wb, h.mid]
    exact A.cut_mono h.ker b.ker_le_full
  · rw [A.src_arr wa, A.src_arr wb, h.mid]

theorem cut_sup (hu : U ≤ X.full) (hv : V ≤ X.full) : A.cut X (U ⊔ V) = A.cut X U ⊔ A.cut X V := by
  have huv := sup_le hu hv
  refine le_antisymm ?_ (sup_le (A.cut_mono le_sup_left huv) (A.cut_mono le_sup_right huv))
  -- The sum of the two projections maps the box onto the join.
  have sum := map_copair_box (f := X.id) (g := X.id) rfl rfl rfl U V
  rw [Arr.copair, src_id, id_comp (tgt_fst X X), id_comp (tgt_snd X X),
    map_id, map_id, inf_eq_left.mpr hu, inf_eq_left.mpr hv] at sum
  have par : (X.fst X).Par (X.snd X) := ⟨rfl, rfl⟩
  have bound := X.box_le_full X U V
  have image := A.laws.cut_map (w.add par (w.fst ..) (w.snd ..)) bound
  rw [sum, A.laws.arr_add par (w.fst ..) (w.snd ..)] at image
  refine image.le.trans ((map_add_le ..).trans ?_)
  have left := A.laws.cut_map (w.fst X X) bound
  have right := A.laws.cut_map (w.snd X X) bound
  rw [map_fst_box, inf_eq_left.mpr hu] at left
  rw [map_snd_box, inf_eq_left.mpr hv] at right
  exact sup_le_sup left.ge right.ge

end Action
end Wires

end OAI.NumberTheory.BSD.RADCOM.Builder
