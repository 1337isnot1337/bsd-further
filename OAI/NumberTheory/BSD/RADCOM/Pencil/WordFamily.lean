/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Word
import OAI.NumberTheory.BSD.RADCOM.Pencil.Assoc
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordAPI

/-!
# Simultaneous strict products

Orient the binary splittings of a word towards one letter. Nested
splittings agree by triple associativity, so on any two grids we can
compare through their intersection splitting. Glue the products to
obtain the inductive step for `WordService` relative to `Pen.Laws`.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Pen.WordFamily
open Sheet Filter
variable {T : Tower} {C : Sheet} {ι : Type*}

/-! ## Gluing on cofinal grids -/

section
variable [T.Laws] [Laws] [C.Tensor] [C.Tag] [C.Linear KB]
variable (P : ι → Pen T C) (D : ι → Set (HMat ℕ)) (color : Set ℝ)

/-- Glue pens agreeing on chart overlaps. Tag off the charts. -/
theorem glue
    [Nonempty ι]
    (ink : color.Nonempty) (fine : ∀ i, (P i).Fine)
    (supp : ∀ i j, (P i).supp = (P j).supp)
    (dom : ∀ i j, (P i).dom = (P j).dom) (sub : ∀ i, D i ⊆ (P i).dom)
    (large : ∀ i, ∀ᶠ q : ℚ in atTop, q • HMat.diagId (P i).supp ∈ D i)
    (overlap : ∀ i j, (P i).EqOn (P j) (D i ∩ D j))
    (colors : ∀ i, ∀ u ∈ D i, ((P i).obj u).Colors color)
    : ∃ F : Pen T C,
      F.Fine ∧ F.Colors color
        ∧ ∀ i, F.supp = (P i).supp ∧ F.dom = (P i).dom ∧ F.EqOn (P i) (D i) := by
  let i₀ : ι := Classical.ofNonempty
  have large' (i j) : ∀ᶠ q : ℚ in atTop, q • HMat.diagId (P i).supp ∈ D j := by
    rw [supp i j]; exact large j
  have cmp (i) : ∃ a, (P i₀).IsoOn (P i) a (D i) ∧ Set.EqOn a (P i₀).id (D i₀ ∩ D i) := by
    obtain ⟨iso, e⟩ :=
      (overlap i₀ i).extend (fine i₀).lex (fine i).lex (Set.inter_subset_inter (sub i₀) (sub i))
        (cofinal_of_eventually_diag ((large' i i₀).and (large i)))
    exact ⟨_, (iso.right (dom i i₀).le).mono (sub i), e⟩
  choose a ha e using cmp
  have coherent (i j) : Set.EqOn (a i) (a j) (D i ∩ D j) := by
    apply ((ha i).toHomOn.mono Set.inter_subset_left).eq_of_cofinal
      (((ha j).toHomOn.mono Set.inter_subset_right).of_eqOn (.refl ..) (overlap i j)) (fine i).lex
      (Set.inter_subset_left.trans (sub i)) (Set.inter_subset_right (s := D i₀))
      (cofinal_of_eventually_diag ((large' i i₀).and ((large i).and (large' i j))))
    intro u hu
    exact (e i ⟨hu.1, hu.2.1⟩).trans (e j ⟨hu.1, hu.2.2⟩).symm
  have move (u)
      : ∃ f : C.Arr,
        f.src = (P i₀).obj u ∧ f.Iso ∧ f.tgt.Colors color ∧ ∀ i, u ∈ D i → a i u = f := by
    by_cases h : ∃ i, u ∈ D i
    · obtain ⟨i, hu⟩ := h
      exact ⟨
        _,
        (ha i).src hu,
        (ha i).isIso hu,
        by rw [(ha i).tgt hu]; exact colors i u hu,
        fun j hv => coherent j i ⟨hv, hu⟩
      ⟩
    · obtain ⟨r, hr⟩ := ink
      exact ⟨
        _,
        Ob.src_enter _ r,
        Ob.iso_enter ..,
        by rw [Ob.tgt_enter]; exact .tag _ hr,
        fun i hu => (h ⟨i, hu⟩).elim
      ⟩
  choose f src iso colored matchEq using move
  have h := ((P i₀).isoOn_relabel (D := (P i₀).dom) (fun u _ => src u) (fun u _ => iso u)).symm
  refine ⟨
    (P i₀).relabel f,
    ⟨h.ex_congr (fine i₀).ex rfl rfl, h.linear (fine i₀).linear Set.Subset.rfl, (fine i₀).nonempty⟩,
    fun u _ => colored u,
    fun i => ⟨supp i₀ i, dom i₀ i, ?_⟩
  ⟩
  exact ((ha i).congr fun u => matchEq u i).eqOn_relabel

end

/-! ## Word induction step -/

variable [C.Tensor] [C.Linear KB] [C.Tag]
variable {α : Type} [DecidableEq α]
variable {P : Finset α → Pen T C} {color : α → Set ℝ} {S a b : Finset α} {V : C.Ob → Prop}

/-- Word data with the top product missing. -/
structure MissingTop (P : Finset α → Pen T C) (color : α → Set ℝ) (S : Finset α) (V : C.Ob → Prop)
    : Prop where
  input : WordInput P color S V
  strict {a : Finset α} : a ⊂ S → StrictOn P color a
  large : 1 < S.card

namespace MissingTop
variable (h : MissingTop P color S V)
include h

theorem supp (ha : a ⊂ S) : (P a).supp = a.biUnion fun i => (P {i}).supp :=
  (h.strict ha).supp Finset.Subset.rfl

theorem colors (ha : a ⊂ S) : (P a).Colors (⋃ i ∈ a, color i) :=
  (h.strict ha).colors Finset.Subset.rfl

theorem colors_full (ha : a ⊂ S) : (P a).Colors (⋃ i ∈ S, color i) :=
  (h.colors ha).mono (Set.biUnion_subset_biUnion_left ha.1)

/-- Nested splits are two parenthesizations of the same three factors. -/
theorem nested [T.BasicLaws] (hab : a ⊆ b) (hb : b ⊂ S) (ha : S \ a ⊂ S)
    {A B : Pen T C} (p : A.Product (P a) (P (S \ a))) (q : B.Product (P b) (P (S \ b)))
    (hp : A.Act) (hq : B.Act) :
    B.supp = A.supp ∧ B.dom = A.dom ∧
      B.EqOn A (boxDom (P b).dom (P (S \ b)).dom ∩ boxDom (P a).dom (P (S \ a)).dom) := by
  have pl := (h.strict hb).product hab Finset.sdiff_subset Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset hab] at pl
  have pr := (h.strict ha).product (Finset.sdiff_subset_sdiff hb.1 Finset.Subset.rfl)
    (Finset.sdiff_subset_sdiff Finset.Subset.rfl hab)
    (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)
  rw [Finset.union_comm, Finset.sdiff_union_sdiff_cancel hb.1 hab] at pr
  have dom {s} (hs : s ⊂ S) := ((h.strict hs).ex Finset.Subset.rfl).toDomain
  have l := dom (hab.trans_ssubset hb)
  have m := dom (Finset.sdiff_subset.trans_ssubset hb : b \ a ⊂ S)
  have r := dom ((Finset.sdiff_subset_sdiff Finset.Subset.rfl hab).trans_ssubset ha)
  refine ⟨q.assoc_supp pl.toJoint p.toJoint pr.toJoint,
    q.assoc_dom pl p pr l.toWidths m.toWidths r.toWidths, ?_⟩
  rw [pl.assoc_overlap pr l m r q.disjoint]
  exact q.assoc_eqOn pl.toJoint p.toJoint pr.toJoint hq hp l.toWidths m.toWidths r.toWidths

variable [T.Laws] [Laws]

theorem sound (ha : a ⊂ S) : (P a).Sound V :=
  (h.strict ha).sound (h.input.mono ha.1) Finset.Subset.rfl

variable [C.Reg] [C.Compatible KB]

theorem top
    : ∃ F : Pen T C,
      F.Fine ∧ F.Colors (⋃ i ∈ S, color i)
        ∧ ∀ ⦃a b : Finset α⦄, a ⊂ S → b ⊂ S → Disjoint a b → a ∪ b = S → F.Product (P a) (P b) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one h.large)
  -- Orient every split towards i. Intersecting two left factors then gives another split.
  let J := {a : Finset α // a ⊂ S ∧ i ∈ a}
  have : Nonempty J :=
    ⟨⟨{i}, ⟨Finset.singleton_subset_iff.mpr hi,
      fun hs => h.large.not_ge (by simpa using Finset.card_le_card hs)⟩, by simp⟩⟩
  have co (j : J) : S \ j.1 ⊂ S :=
    ⟨Finset.sdiff_subset, fun k => (Finset.mem_sdiff.mp (k hi)).2 j.2.2⟩
  let Q (j : J) := (P j.1).prod (P (S \ j.1))
  let D (j : J) := boxDom (P j.1).dom (P (S \ j.1)).dom
  have l (j : J) := (h.sound j.2.1).fine
  have r (j : J) := (h.sound (co j)).fine
  have ready (j : J) : (P j.1).Ready (P (S \ j.1)) := by
    apply h.input.closed.ready (h.sound j.2.1) (h.sound (co j))
    rw [h.supp j.2.1, h.supp (co j)]
    exact h.input.disjoint_biUnion j.2.1.1 Finset.sdiff_subset Finset.disjoint_sdiff
  have prod (j : J) : (Q j).Product (P j.1) (P (S \ j.1)) := (ready j).product
  have fine (j : J) : (Q j).Fine :=
    ⟨(ready j).ex (l j).ex (r j).ex, (ready j).linear,
      (prod j).nonempty (l j).nonempty (r j).nonempty⟩
  -- Both charts agree with the intersection chart throughout their overlap.
  have matchQ (a b : J) :
      (Q a).supp = (Q b).supp ∧ (Q a).dom = (Q b).dom ∧ (Q a).EqOn (Q b) (D a ∩ D b) := by
    let m : J := ⟨a.1 ∩ b.1, Finset.inter_subset_left.trans_ssubset a.2.1,
      Finset.mem_inter.mpr ⟨a.2.2, b.2.2⟩⟩
    have compare (j : J) (hm : m.1 ⊆ j.1) :=
      h.nested hm j.2.1 (co m) (prod m) (prod j) (fine m).act (fine j).act
    obtain ⟨sa, da, ea⟩ := compare a Finset.inter_subset_left
    obtain ⟨sb, db, eb⟩ := compare b Finset.inter_subset_right
    have split (j : J) {w} (hw : w ∈ D j) :=
      (l j).domain.toWidths.splitAt (r j).domain.toWidths (prod j).disjoint hw
    have sub : D a ∩ D b ⊆ D m := by
      rintro w ⟨ha, hb⟩
      apply ((prod m).boxDom_iff_splitAt (l m).domain (r m).domain (da.le ((prod a).subset ha))).mpr
      have eq : (P m.1).supp = (P a.1).supp ∩ (P b.1).supp := by
        rw [h.supp m.2.1, h.supp a.2.1, h.supp b.2.1]
        exact h.input.inter_biUnion a.2.1.1 b.2.1.1
      rw [eq]
      exact (split a ha).inter (split b hb)
    exact ⟨sa.trans sb.symm, da.trans db.symm,
      (ea.mono (Set.subset_inter Set.inter_subset_left sub)).trans
        (eb.symm.mono (Set.subset_inter Set.inter_subset_right sub))⟩
  obtain ⟨F, hf, col, eq⟩ :=
    glue Q D (⋃ i ∈ S, color i) ((h.input.ink hi).mono (Set.subset_biUnion_of_mem hi)) fine
      (fun a b => (matchQ a b).1) (fun a b => (matchQ a b).2.1) (fun j => (prod j).subset)
      (fun j => by
        rw [(prod j).supp]
        exact boxDom_eventually_diag ((l j).eventually_diag (l j).nonempty)
          ((r j).eventually_diag (r j).nonempty) (prod j).disjoint)
      (fun a b => (matchQ a b).2.2)
      (by
        rintro j _ ⟨u, hu, v, hv, rfl⟩
        rw [(prod j).obj hu hv]
        exact .mul (h.colors_full j.2.1 hu) (h.colors_full (co j) hv))
  have left {a b} (ha : a ⊂ S) (hd : Disjoint a b) (e : a ∪ b = S) (hi : i ∈ a)
      : F.Product (P a) (P b) := by
    let j : J := ⟨a, ha, hi⟩
    rw [← show S \ a = b by rw [← e, Finset.union_sdiff_cancel_left hd]]
    exact (prod j).of_eqOn (eq j).1 (eq j).2.1 (eq j).2.2
  refine ⟨F, hf, col, ?_⟩
  intro a b ha hb hd e
  rw [← e] at hi
  rcases Finset.mem_union.mp hi with ha' | hb'
  · exact left ha hd e ha'
  · exact (left hb hd.symm ((Finset.union_comm ..).trans e) hb').symm
      ((h.colors hb).apart (h.colors ha) (h.input.separate_iUnion hb.1 ha.1 hd.symm))

/-- Fill in a missing top word. -/
theorem extend : ∃ Q, (∀ ⦃a⦄, a ⊂ S → Q a = P a) ∧ StrictOn Q color S := by
  obtain ⟨F, fine, col, prod⟩ := h.top
  let Q a := if a = S then F else P a
  have qS : Q S = F := ite_eq_left rfl
  have eq {a} (ha : a ⊂ S) : Q a = P a := ite_eq_right (Finset.ssubset_iff_subset_ne.mp ha).2
  have em : ∅ ⊂ S :=
    Finset.empty_ssubset.mpr (Finset.card_pos.mp (lt_trans Nat.zero_lt_one h.large))
  refine ⟨Q, fun _ => eq, .of_nonempty (by rw [eq em]; exact h.input.unit) ?_ ?_⟩
  · intro a ha _
    by_cases e : a = S
    · rw [e, qS]
      exact ⟨fine.ex, fine.linear, col⟩
    · have pa := Finset.ssubset_iff_subset_ne.mpr ⟨ha, e⟩
      rw [eq pa]
      exact ⟨(h.sound pa).ex, (h.sound pa).linear, h.colors pa⟩
  · rintro a b ha hb hd ⟨i, hi⟩ ⟨j, hj⟩
    have pa : a ⊂ S := ⟨ha, fun t => Finset.disjoint_right.mp hd hj (t (hb hj))⟩
    have pb : b ⊂ S := ⟨hb, fun t => Finset.disjoint_left.mp hd hi (t (ha hi))⟩
    rw [eq pa, eq pb]
    by_cases e : a ∪ b = S
    · rw [e, qS]; exact prod pa pb hd e
    · have pab := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset ha hb, e⟩
      rw [eq pab]
      exact (h.strict pab).product Finset.subset_union_left Finset.subset_union_right hd

end MissingTop

/-! ## Dependent choices -/

/-- Well-founded local constraint recursion. -/
theorem local_choice
    {A B : Type*} [PartialOrder A] [WellFoundedLT A] [Nonempty B]
    (G : (A → B) → A → Prop) (congr : ∀ ⦃f g x⦄, (∀ y ≤ x, f y = g y) → G f x → G g x)
    (step : ∀ f x, (∀ y < x, G f y) → ∃ g, (∀ y < x, g y = f y) ∧ G g x)
    : ∃ f, ∀ x, G f x := by
  classical
  choose! next agree good using step
  let recStep (x : A) (r : ∀ y : A, y < x → B) :=
    next (fun y => if h : y < x then r y h else Classical.ofNonempty) x x
  let f : A → B := wellFounded_lt.fix recStep
  refine ⟨f, fun x => wellFounded_lt.induction x ?_⟩
  intro x ih
  let p : A → B := fun y => if _ : y < x then f y else Classical.ofNonempty
  have gp (y) (hy : y < x) : G p y :=
    congr (fun _ h => by symm; exact dite_eq_left (lt_of_le_of_lt h hy)) (ih y hy)
  refine congr ?_ (good p x gp)
  intro y hy
  rcases lt_or_eq_of_le hy with h | rfl
  · exact (agree p x gp y h).trans (dite_eq_left h)
  · exact (wellFounded_lt.fix_eq recStep y).symm

variable [T.Laws] [Laws] [C.Reg] [C.Compatible KB]

theorem exists_word (P : Finset α → Pen T C) (color : α → Set ℝ) : ∃ Q, WordOutput P color Q := by
  let G (Q : Finset α → Pen T C) (S : Finset α) :=
    ((S.card ≤ 1 ∨ StrictOn P color S) → Q S = P S)
      ∧ (∀ V, WordInput P color S V → StrictOn Q color S)
  have aux : ∃ Q, ∀ S, G Q S := by
    refine local_choice G ?_ ?_
    · intro F F' S e g
      exact ⟨
        fun h => (e S le_rfl).symm.trans (g.1 h),
        fun V h => (g.2 V h).congr fun a ha => (e a ha).symm
      ⟩
    intro F S ih
    by_cases hfix : S.card ≤ 1 ∨ StrictOn P color S
    · refine ⟨P, fun a ha => ((ih a ha).1 ?_).symm, fun _ => rfl, fun _ h => ?_⟩
      · exact hfix.imp ((Finset.card_le_card ha.le).trans) (fun r => r.mono ha.le)
      · exact hfix.elim h.strict_small (fun h => h)
    have large : 1 < S.card := lt_of_not_ge (mt Or.inl hfix)
    by_cases hi : ∃ V, WordInput P color S V
    · obtain ⟨V, h⟩ := hi
      have eq (a) (ha : a ⊆ S) (small : a.card ≤ 1) : F a = P a := by
        have ne : a ≠ S := fun e => (not_le.mpr large) (e ▸ small)
        exact (ih a (lt_of_le_of_ne ha ne)).1 (.inl small)
      have mtp : MissingTop F color S V := ⟨
        h.congr (eq ∅ (Finset.empty_subset S) (by simp))
          (fun i hi => eq {i} (Finset.singleton_subset_iff.mpr hi) (by simp)),
        fun {a} ha => (ih a ha).2 V (h.mono ha.1),
        large
      ⟩
      obtain ⟨Q, e, q⟩ := mtp.extend
      exact ⟨Q, fun _ h => e h, fun h => (hfix h).elim, fun _ _ => q⟩
    · exact ⟨F, fun _ _ => rfl, fun h => (hfix h).elim, fun _ h => (hi ⟨_, h⟩).elim⟩
  obtain ⟨Q, q⟩ := aux
  have q₀ := (q ∅).1 (.inl (by simp))
  have q₁ (i) := (q {i}).1 (.inl (by simp))
  have sound {S V} (h : WordInput P color S V) :=
    ((q S).2 V h).sound (h.congr q₀ (fun i _ => q₁ i)) Finset.Subset.rfl
  exact ⟨
    Q,
    q₀,
    q₁,
    fun h => (q _).2 _ h,
    fun _ p => (q _).1 (.inr p),
    fun h => (sound h).all,
    fun h => (sound h).nonempty
  ⟩

end OAI.NumberTheory.BSD.RADCOM.Pen.WordFamily

namespace OAI.NumberTheory.BSD.RADCOM.Pen

public theorem wordService [Laws] : WordService where
  build := WordFamily.exists_word

end OAI.NumberTheory.BSD.RADCOM.Pen
