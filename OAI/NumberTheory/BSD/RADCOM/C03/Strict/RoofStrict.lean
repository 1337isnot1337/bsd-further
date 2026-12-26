module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Force
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Roof-preserving maps are strict

Let `K` lie over a strict generic functor `g`, with identity generic
comparisons, and preserve roofs and bundles. Most laws compare an arrow with
an identity, inclusion or projection that it agrees with generically. The
criteria in `Coh/Force` then ask for agreement on roofs, away from bundles.
For tensors, sums, subobjects and tags, this reduces to the roof sources,
which are bundles. For quotients the roof law suffices. The unit is a
bundle, and zero is checked on objects.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Arr Ob

variable {W V : Coh} [W.Strict] [V.Strict]

/-- `K` lies over `g` and preserves bundles and roofs. -/
structure RoofMap (K : W.C.Map V.C) [K.Total] [K.PP] [K.Sym]
    (g : W.G.Map V.G) : Prop where
  ob (A) : V.η.ob (K.ob A) = g.ob (W.η.ob A)
  arr (f) : V.η.arr (K.arr f) = g.arr (W.η.arr f)
  unit : V.η.arr K.unit = 1
  split (A B) : V.η.arr (K.split A B) = (V.η.ob (K.ob A) * V.η.ob (K.ob B)).id
  bundle (A) : V.Bundle (K.ob A) ↔ W.Bundle A
  roof (A) : K.arr (W.roof A) = V.roof (K.ob A)

namespace RoofMap

variable {K : W.C.Map V.C} [K.Total] [K.PP] [K.Sym]
variable {g : W.G.Map V.G} (h : RoofMap K g) {A B : W.C.Ob} {U : W.C.Cut}
include h

theorem src_roof (A) : K.ob (W.roof A).src = (V.roof (K.ob A)).src := by
  rw [← h.roof, K.src_arr]

private theorem split_of (A B)
    (r : ¬ W.Bundle (A * B) → K.split (W.roof A).src (W.roof B).src =
      (K.ob (W.roof A).src * K.ob (W.roof B).src).id) :
    K.split A B = (K.ob A * K.ob B).id := by
  apply V.compare_tgt (K.split_on A B) (K.iso_splitT A B)
  · rw [h.split, V.η.ob_mulT]
  · intro n
    have nb := (h.bundle _).not.mp n
    have n' := (V.bundle_iso (K.split_on A B) (K.iso_splitT A B)).not.mp n
    have nat := K.split_natT (W.roof A) (W.roof B)
    rw [W.roof_tgt, W.roof_tgt, r nb] at nat
    rwₒ [← h.roof, W.roof_mul nb, ← nat, comp_id, h.roof, h.roof, V.roof_mul n']

theorem split_id (A B) : K.split A B = (K.ob A * K.ob B).id :=
  h.split_of A B fun _ => h.split_of _ _ fun n =>
    (n ((W.roof_src A).mul (W.roof_src B))).elim

theorem unit_one : K.unit = 1 := by
  rw [← id_one]
  apply V.compare_tgt K.unit_on K.iso_unit
  · rw [h.unit, V.η.ob_one, id_one]
  · exact fun n => (n ((h.bundle 1).mpr W.bundle_one)).elim

variable [g.Total] [g.PP]

theorem cut (u : U ≤ A.full) : V.η.cut (K.cut U) = g.cut (W.η.cut U) := by
  rw [← im_incl u, K.cut_imT, V.η.cut_imT, h.arr, W.η.cut_imT, g.cut_imT]

variable [g.Sym] [g.Strict]

theorem proj (u : U ≤ A.full) : K.arr (A.proj U) = (K.ob A).proj (K.cut U) := by
  apply V.force_proj (B := K.ob (A.quot U)) (by wt) (K.epi_arrT (epi_proj ..))
  · rw [← K.cut_kerT, ker_proj u]
  · rw [h.arr, W.η.arr_projT u, g.arr_projT (W.η.cut_le_fullT u), h.ob, h.cut u]
  · intro n
    rw [← h.roof, ← h.roof, W.roof_quot u ((h.bundle _).not.mp n), K.arr_compT (by wt)]

/-- Reduce an inclusion to the induced inclusion on the roof source. -/
private theorem incl_of (u : U ≤ A.full)
    (r : ¬ W.Bundle (A.sub U) → K.arr ((W.roof A).src.incl ((W.roof A).comap U)) =
      (K.ob (W.roof A).src).incl (K.cut ((W.roof A).comap U))) :
    K.arr (A.incl U) = (K.ob A).incl (K.cut U) := by
  apply V.force_incl (A := K.ob (A.sub U)) (by wt) (K.mono_arrT (mono_incl ..))
  · rw [← K.cut_imT, im_incl u]
  · rw [h.arr, W.η.arr_inclT u, g.arr_inclT (W.η.cut_le_fullT u), h.ob, h.cut u]
  · intro n
    have nb := (h.bundle _).not.mp n
    rw [← h.roof, ← h.roof, ← K.arr_compT (by wt), W.roof_sub u nb, K.arr_compT (by wt),
      r nb, K.cut_comapT (by wt), K.src_arr]

theorem incl (u : U ≤ A.full) : K.arr (A.incl U) = (K.ob A).incl (K.cut U) :=
  h.incl_of u fun _ => h.incl_of (by wt) fun n => (n (by wt)).elim

private theorem addator_of (A B)
    (r : ¬ W.Bundle (A ⊞ B) → K.addator (W.roof A).src (W.roof B).src =
      (K.ob (W.roof A).src ⊞ K.ob (W.roof B).src).id) :
    K.addator A B = (K.ob A ⊞ K.ob B).id := by
  apply V.compare_tgt (A := K.ob (A ⊞ B)) (by wt) (K.iso_addatorT A B)
  · rw [Map.addator, V.η.arr_pairT (by wt), h.arr, h.arr, V.η.ob_plusT, h.ob, h.ob]
    exact (g.comp W.η).addator_eq_idT A B
  · intro n
    have nat := K.addator_plus (f := W.roof A) (g := W.roof B)
      (by wt) (by wt) (by wt) (by wt)
    rw [W.roof_tgt, W.roof_tgt, r ((h.bundle _).not.mp n)] at nat
    rwₒ [← h.roof, W.roof_plus, nat, comp_id, h.roof, h.roof, V.roof_plus]

theorem addator (A B) : K.addator A B = (K.ob A ⊞ K.ob B).id :=
  h.addator_of A B fun _ => h.addator_of _ _ fun n =>
    (n ((W.roof_src A).plus (W.roof_src B))).elim

private theorem enter_of (A) (r : ℝ)
    (s : ¬ W.Bundle A → K.arr ((W.roof A).src.enter r) =
      (K.ob (W.roof A).src).enter r) :
    K.arr (A.enter r) = (K.ob A).enter r := by
  have i : (K.arr (A.enter r)).Iso := K.iso_arrT (iso_enter A r)
  let q := (K.ob A).enter r ⊚ (K.arr (A.enter r)).inv
  have sq : q ⊚ K.arr (A.enter r) = (K.ob A).enter r := by
    rwₒ [show q = _ from rfl, comp_assoc, i.inv_comp, comp_id]
  have one : q = ((K.ob A).tag r).id := by
    apply V.compare_tgt (A := K.ob (A.tag r)) (by unfold q; wt) (by unfold q; wt)
    · rwₒ [show q = _ from rfl, V.η.arr_compT, V.η.arr_invT i, h.arr, W.η.arr_enterT,
        g.arr_enterT, V.η.arr_enterT, h.ob, Iso.comp_inv, V.η.ob_tagT, h.ob, tgt_enter]
    · intro n
      have nb : ¬ W.Bundle A := fun b =>
        n ((h.bundle _).mpr (b.of_iso (enter_on A r) (iso_enter A r)))
      have a : (W.roof (A.tag r)).src = (W.roof A).src.tag r ∧
          W.roof (A.tag r) ⊚ (W.roof A).src.enter r = A.enter r ⊚ W.roof A :=
        Strict.roof_tag A r
      have b : (V.roof ((K.ob A).tag r)).src = (V.roof (K.ob A)).src.tag r ∧
          V.roof ((K.ob A).tag r) ⊚ (V.roof (K.ob A)).src.enter r =
            (K.ob A).enter r ⊚ V.roof (K.ob A) := Strict.roof_tag (K.ob A) r
      have bs := b.1
      have e := s nb
      rw [h.src_roof] at e
      have ta : (V.roof (K.ob (A.tag r))).src = (V.roof (K.ob A)).src.tag r := by
        rw [← h.src_roof, a.1]
        simpa only [K.tgt_arr, tgt_enter] using congrArg Arr.tgt e
      apply (iso_enter (V.roof (K.ob A)).src r).epi.cancel (by wt) (by wt)
      refine Eq.trans ?_ b.2.symm
      rwₒ [← e, comp_assoc, ← h.roof, ← K.arr_compT, a.2, K.arr_compT, ← comp_assoc,
        sq, h.roof]
  have tq : (K.arr (A.enter r)).tgt = (K.ob A).tag r := by
    simpa only [q, src_comp, src_inv, src_id] using congrArg Arr.src one
  rwₒ [one, id_comp] at sq
  exact sq

theorem enter (A) (r : ℝ) : K.arr (A.enter r) = (K.ob A).enter r :=
  h.enter_of A r fun _ => h.enter_of _ r fun n => (n (W.roof_src A)).elim

/-- Agreement over `g` and on roofs forces preservation of every operation. -/
theorem strict : K.Strict where
  zero := StrictZero.eq_zero _ K.full_ob_zero
  fst A B _ _ := by rwₒ [← K.fst_addator, h.addator, comp_id]
  snd A B _ _ := by rwₒ [← K.snd_addator, h.addator, comp_id]
  incl _ _ _ _ u := h.incl u
  proj _ _ _ _ u := h.proj u
  unit_one := h.unit_one
  split_id A B _ _ := h.split_id A B
  enter A r _ := h.enter A r

end RoofMap
end OAI.NumberTheory.BSD.RADCOM.Coh
