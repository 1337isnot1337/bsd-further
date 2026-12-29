/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Pretopology
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel
import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import Mathlib.Tactic.Choose

namespace OAI.NumberTheory.BSD.RADCOM.Builder.Preadd.Pretopology

open Sheet

variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] {P : Preadd O Hom}
  (T : P.Pretopology)

section
variable {S : Sheet} (F : T.seed.Display S) (hF : F.Simulation) {A B : O}

theorem cut_image (f : Hom A B) : F.cut (T.image f) = (F.arr f).im := by
  rw [← T.map_top, F.cut_map, F.cut_top, Arr.map_full (F.arr_on f).src]

public theorem send_cover (e : Hom A B) (he : T.Cover e) : (F.arr e).Epi := by
  unfold Arr.Epi
  rw [← cut_image, T.image_top he, F.cut_top, (F.arr_on e).tgt]

/-- Every display preserves monos. The inverse image of the bottom cut
is represented by an arrow killed by the mono, hence by zero. -/
theorem send_mono {f : Hom A B} (hf : P.LeftCancel f) : (F.arr f).Mono := by
  obtain ⟨_, u, hu⟩ := T.represent (T.pull f ⊥)
  have h := (T.adj f (T.image u) ⊥).mpr hu.le
  rw [T.push_image, le_bot_iff] at h
  rw [Arr.Mono, F.ker_arr]
  change F.cut (T.pull f ⊥) = ⊥
  rw [← hu, hf u (T.image_bot h), T.image_zero, F.cut_bot]

include hF

/-- Each cut in a displayed object is the image of a displayed mono. -/
theorem realized {U : S.Cut} (hu : U ≤ (F.obj A).full) :
    ∃ (B : O) (m : Hom B A), P.LeftCancel m ∧ (F.arr m).im = U := by
  obtain ⟨V, rfl⟩ := hF.cut_surj hu
  obtain ⟨B, m, hm, rfl⟩ := T.represent_mono V
  exact ⟨B, m, hm, (cut_image T F m).symm⟩

public theorem faithful : Function.Injective (@F.arr A B) := by
  intro f g h
  apply sub_eq_zero.mp
  apply T.image_bot
  rw [← T.map_top]
  exact (hF.arr_eq f g).mp h

/-- An arrow that lifts after precomposition with a cover lifts globally. -/
theorem lift_of_cover {C : O} {f : S.Arr} (hf : f :ₒ F.obj A ⟶ F.obj B)
    {e : Hom C A} (he : T.Cover e) (b : Hom C B) (comm : f ⊚ F.arr e = F.arr b) :
    ∃ k : Hom A B, F.arr k = f := by
  have kills : ∀ ⦃D⦄ (w : Hom D C), P.comp e w = 0 → P.comp b w = 0 := by
    intro D w hw
    apply T.faithful F hF
    rw [F.arr_comp, ← comm, Arr.comp_assoc, ← F.arr_comp, hw, F.arr_zero,
      Arr.comp_zero, hf.tgt, F.arr_zero]
  obtain ⟨k, hk⟩ := T.descend e b he kills
  refine ⟨k, (T.send_cover F e he).cancel (by simp) (by rw [F.tgt_arr, hf.src]) ?_⟩
  rw [← F.arr_comp, hk, comm]

/-- The first projection of the graph is onto. Lift it locally and descend
the second projection along the resulting cover. -/
public theorem full (f : S.Arr) (hf : f :ₒ F.obj A ⟶ F.obj B) :
    ∃ k : Hom A B, F.arr k = f := by
  have hk := hf.graph_le_full
  rw [← hF.obj_plus] at hk
  obtain ⟨U, graph⟩ := hF.cut_surj hk
  have total : T.image (P.id A) ≤ T.seed.map (P.fst A B) U := by
    apply (hF.cut_le _ _).mp
    rw [T.image_id, F.cut_top, F.cut_map, hF.arr_fst, graph, hf.isGraph.total]
  obtain ⟨D, e, q, he, hq, eq⟩ := T.lift_image total
  have inside : F.cut (T.image q) ≤ F.cut U := F.cut_mono hq
  rw [T.cut_image F, graph] at inside
  rw [P.id_comp] at eq
  let b := P.comp (P.snd A B) q
  apply T.lift_of_cover F hF hf he b
  refine Arr.ext ((F.src_arr e).trans (F.src_arr b).symm)
    (hf.tgt.trans (F.tgt_arr b).symm) ?_
  intro x
  have hx := inside ((F.arr q).apply_mem_im x)
  simp only [b, eq, F.arr_comp, hF.arr_fst, hF.arr_snd, Arr.comp_apply]
  exact (hf.mem_graph.mp hx).2

theorem regular : Nonempty S.Reg := by
  have H (X : S.Ob) (U : S.Cut) (hu : U ≤ X.full) :
      ∃ i : S.Arr, i.tgt = X ∧ i.Mono ∧ i.im = U := by
    obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
    obtain ⟨_, m, hm, eq⟩ := T.realized F hF hu
    exact ⟨F.arr m, F.tgt_arr m, T.send_mono F hm, eq⟩
  choose incl tgt mono im using H
  exact ⟨⟨incl, tgt, mono, im⟩⟩

end

public theorem exists_rep :
    ∃ (S : Sheet) (F : T.seed.Display S), F.Simulation ∧ Nonempty S.Reg := by
  obtain ⟨Z, e⟩ := T.has_zero
  obtain ⟨S, F, h, _, _⟩ := T.seed_weakPB.exists_simulation Z
    (by rw [← T.image_id, e, T.image_zero])
  exact ⟨S, F, h, T.regular F h⟩

end OAI.NumberTheory.BSD.RADCOM.Builder.Preadd.Pretopology
