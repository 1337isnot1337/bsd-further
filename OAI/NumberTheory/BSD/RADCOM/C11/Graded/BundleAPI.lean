/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Bundle

/-!
# Filtration biproduct API

`Bundle` certifies that its total filtration is the direct sum of a finite
family with prescribed biproduct structures on bases and gradeds. We show
endpoints and cut grading are compatible with this sum, then prove the
universal property for `Fil.Over`.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

/-- A property closed under bottom and binary joins holds on a box if it holds
on the image of each summand under its inclusion. -/
theorem Stack.box_induction {C : Sheet} {ι : Type*} [Finite ι] (a : C.Stack ι)
    {U : ι → C.Cut} {P : C.Cut → Prop} (hbot : P ⊥)
    (hsup : ∀ X, P X → ∀ Y, P Y → P (X ⊔ Y))
    (hinc : ∀ i, P ((a.inc i).map (U i))) : P (a.box U) := by
  let := Fintype.ofFinite ι
  rw [Stack.box_eq]
  exact Finset.sup_induction hbot hsup fun i _ => hinc i

namespace Fil

variable {C : Sheet} {γ : Type} [Finite γ] {ι : Type*} [Finite ι]
  {f : ι → C.Fil γ} {g h : C.Fil γ} {a b : C.Stack ι}
  {x y : C.Arr}

theorem Over.pull_map (ho : g.Over h x y) (U : C.Cut) (k : γ) :
    h.pull k (y.map U) = x.map (g.pull k U) ⊔ h.lo k := by
  rw [pull, ← Arr.map_comp, ho.pr, Arr.map_comp]
  exact (ho.cell_over k).pull_map _

theorem Over.map_pull_le (ho : g.Over h x y) {U V : C.Cut}
    (hu : y.map U ≤ V) (k : γ) : x.map (g.pull k U) ≤ h.pull k V := by
  apply le_trans _ (h.pull_mono k hu)
  rw [ho.pull_map]
  exact le_sup_left

namespace Bundle
variable (hb : Bundle f g a b)
include hb

theorem valid (i : ι) : (f i).Valid := (hb.inc i).src

theorem base_part (i : ι) : a.part i = (f i).base :=
  (a.src_inc i).symm.trans (hb.inc i).arr.src

theorem gr_part (i : ι) : b.part i = (f i).gr :=
  (b.src_inc i).symm.trans (hb.inc i).gr.src

theorem lo (k : γ) : g.lo k = a.box (fun i => (f i).lo k) := by
  apply le_antisymm
  · exact (a.le_box_iff (hb.base ▸ hb.total.lo_le k)).mpr fun i => hb.pr_lo i k
  · exact a.box_le_iff.mpr fun i => (hb.inc i).lo k

/-- To bound a pullback, check its image on each graded summand and cover the lower cut. -/
theorem pull_box (U : ι → C.Cut) (k : γ) :
    g.pull k (b.box U) = a.box (fun i => (f i).pull k (U i)) := by
  apply le_antisymm
  · let V := fun i => (f i).pull k (U i)
    have hl : g.lo k ≤ a.box V := by
      rw [hb.lo]
      exact a.box_mono fun i => (f i).lo_le_pull k (U i)
    refine b.box_induction (P := fun X => g.pull k X ≤ a.box V) ?_ ?_ ?_
    · rw [pull_bot]
      exact hl
    · intro X hX Y hY
      rw [hb.total.pull_sup]
      exact sup_le hX hY
    · intro i
      rw [(hb.inc i).pull_map]
      exact sup_le (a.map_inc_le_box V i) hl
  · exact a.box_le_iff.mpr fun i => (hb.inc i).map_pull_le (b.map_inc_le_box U i) k

theorem hi (k : γ) : g.hi k = a.box (fun i => (f i).hi k) := by
  rw [← hb.total.pull_full, ← hb.gr, ← b.box_full, hb.pull_box]
  exact congrArg a.box (funext fun i => by rw [hb.gr_part, (hb.valid i).pull_full])

/-- The graded projection is determined by its composites with the inclusions. -/
theorem pr (i : ι) : g.Over (f i) (a.pr i) (b.pr i) := by
  have hs : g.Span (f i) (a.pr i) := by
    refine ⟨hb.total, hb.valid i, by simp [hb.base, hb.base_part], hb.pr_lo i, fun k => ?_⟩
    rw [hb.hi, Stack.map_pr_box']
    exact inf_le_left
  refine ⟨hs, b.inc_ext (X := (f i).gr) (by rw [hb.gr]; exact hs.over.gr)
    (by simp [hb.gr_part]) fun j => (hs.over.comp (hb.inc j)).unique ?_⟩
  by_cases e : i = j
  · subst j
    rw [a.pr_inc, b.pr_inc, hb.base_part, hb.gr_part]
    exact (hb.valid i).over_id
  · simp only [a.pr_inc_ne e, b.pr_inc_ne e, hb.base_part, hb.gr_part]
    exact (hb.valid j).over_zero (hb.valid i)

theorem chain [LinearOrder γ] (hf : ∀ i, (f i).Chain) : g.Chain where
  toValid := hb.total
  step h := by
    rw [hb.hi, hb.lo]
    exact congrArg a.box (funext fun i => (hf i).step h)
  first h := by
    rw [hb.lo, ← a.box_bot]
    exact congrArg a.box (funext fun i => (hf i).first h)
  last h := by
    rw [hb.hi, ← hb.base, ← a.box_full]
    exact congrArg a.box (funext fun i => by rw [hb.base_part, (hf i).last h])
  empty h := by
    rw [← hb.base, ← a.box_full, ← a.box_bot]
    exact congrArg a.box (funext fun i => by rw [hb.base_part, (hf i).empty h])

theorem over_lift (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, h.Over (f i) (x i) (y i)) :
    h.Over g (a.lift h.base x) (b.lift h.gr y) := by
  rw [Stack.lift, Stack.lift, hb.base, hb.gr]
  exact hh.over_sumAll hb.total fun i => (hb.inc i).comp (he i)

theorem over_desc (hh : h.Valid) {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over h (x i) (y i)) :
    g.Over h (a.desc h.base x) (b.desc h.gr y) := by
  rw [Stack.desc, Stack.desc, hb.base, hb.gr]
  exact hb.total.over_sumAll hh fun i => (he i).comp (hb.pr i)

theorem over_of_inc (hh : h.Valid)
    (hx : x :ₒ a.total ⟶ h.base) (hy : y :ₒ b.total ⟶ h.gr)
    (he : ∀ i, (f i).Over h (x ⊚ a.inc i) (y ⊚ b.inc i)) :
    g.Over h x y := by
  have k := hb.over_desc hh he
  rwa [a.desc_comp_inc hx, b.desc_comp_inc hy] at k

theorem over_of_pr (hh : h.Valid)
    (hx : x :ₒ h.base ⟶ a.total) (hy : y :ₒ h.gr ⟶ b.total)
    (he : ∀ i, h.Over (f i) (a.pr i ⊚ x) (b.pr i ⊚ y)) :
    h.Over g x y := by
  have k := hb.over_lift hh he
  rwa [a.lift_pr_comp hx, b.lift_pr_comp hy] at k

theorem over_diag {a' b' : C.Stack ι} {f' : ι → C.Fil γ}
    (hb' : Bundle f' h a' b') {x y : ι → C.Arr}
    (he : ∀ i, (f i).Over (f' i) (x i) (y i)) :
    g.Over h (a.diag a' x) (b.diag b' y) := by
  rw [Stack.diag_eq_lift, Stack.diag_eq_lift, hb.base, hb.gr]
  exact hb'.over_lift hb.total fun i => (he i).comp (hb.pr i)

theorem over_mat {κ : Type*} [Finite κ] {a' b' : C.Stack κ}
    {f' : κ → C.Fil γ} (hb' : Bundle f' h a' b')
    {x y : κ → ι → C.Arr} (he : ∀ j i, (f i).Over (f' j) (x j i) (y j i)) :
    g.Over h (a.mat a' x) (b.mat b' y) := by
  rw [Stack.mat_eq_lift, Stack.mat_eq_lift, hb.base, hb.gr]
  apply hb'.over_lift hb.total
  intro j
  rw [hb'.base_part, hb'.gr_part]
  exact hb.over_desc (hb'.valid j) (he j)

theorem over_compare {a' b' : C.Stack ι} (hb' : Bundle f h a' b') :
    g.Over h (a.compare a') (b.compare b') := by
  rw [Stack.compare_eq_lift, Stack.compare_eq_lift, hb.base, hb.gr]
  exact hb'.over_lift hb.total hb.pr

end Bundle

namespace Amp
variable (ha : Amp g h a b)
include ha

theorem chain [LinearOrder γ] (hg : g.Chain) : h.Chain :=
  ha.toBundle.chain fun _ => hg

end Amp
end Fil
end OAI.NumberTheory.BSD.RADCOM.Sheet
