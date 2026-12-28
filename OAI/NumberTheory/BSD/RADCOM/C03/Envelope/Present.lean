/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Pretopology
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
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

theorem im_bot_iff (f : Hom A B) : (F.arr f).im = ⊥ ↔ f = 0 := by
  rw [← Arr.eq_zero_iff_im (F.arr_on f), ← F.arr_zero]
  exact (T.faithful F hF).eq_iff

theorem send_mono {f : Hom A B} (hf : P.LeftCancel f) : (F.arr f).Mono := by
  have k := (F.arr f).ker_le_full
  rw [(F.arr_on f).src] at k
  obtain ⟨_, g, _, hg⟩ := realized T F hF k
  rw [Arr.Mono, ← hg, im_bot_iff T F hF]
  apply hf
  rw [← im_bot_iff T F hF, F.arr_comp, Arr.im_comp, hg, Arr.map_ker]

/-- The first projection of a mono representing a graph is monic and has
full image. A section followed by the second projection lifts the arrow. -/
public theorem full (f : S.Arr) (hf : f :ₒ F.obj A ⟶ F.obj B) :
    ∃ k : Hom A B, F.arr k = f := by
  have hk := hf.graph_le_full
  rw [← hF.obj_plus] at hk
  obtain ⟨C, r, hr, graph⟩ := T.realized F hF hk
  let a := P.comp (P.fst A B) r
  let b := P.comp (P.snd A B) r
  have comm : f ⊚ F.arr a = F.arr b := by
    refine Arr.ext ((F.src_arr a).trans (F.src_arr b).symm)
      (hf.tgt.trans (F.tgt_arr b).symm) ?_
    intro x
    have h := (F.arr r).apply_mem_im x
    rw [graph, hf.mem_graph] at h
    simp only [a, b, F.arr_comp, hF.arr_fst, hF.arr_snd, Arr.comp_apply]
    exact h.2
  have mono : P.LeftCancel a := by
    intro D w hw
    have bw : P.comp b w = 0 := by
      apply T.faithful F hF
      rw [F.arr_comp, ← comm, Arr.comp_assoc, ← F.arr_comp, hw, F.arr_zero,
        Arr.comp_zero, hf.tgt, F.arr_zero]
    apply hr
    rw [← P.pair_eta r, P.pair_comp, hw, bw, Preadd.pair, P.comp_zero, P.comp_zero,
      add_zero]
  have total : T.image (P.id A) ≤ T.image a := by
    apply (hF.cut_le _ _).mp
    rw [T.image_id, F.cut_top, cut_image, F.arr_comp, hF.arr_fst, Arr.im_comp,
      graph, hf.isGraph.total]
  obtain ⟨s, hs⟩ := T.factor_through mono total
  refine ⟨P.comp b s, ?_⟩
  rw [F.arr_comp, ← comm, Arr.comp_assoc, ← F.arr_comp, hs, F.arr_id, Arr.comp_id hf.src]

theorem regular : Nonempty S.Reg := by
  have H (X : S.Ob) (U : S.Cut) (hu : U ≤ X.full) :
      ∃ i : S.Arr, i.tgt = X ∧ i.Mono ∧ i.im = U := by
    obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
    obtain ⟨_, m, hm, eq⟩ := T.realized F hF hu
    exact ⟨F.arr m, F.tgt_arr m, T.send_mono F hF hm, eq⟩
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
