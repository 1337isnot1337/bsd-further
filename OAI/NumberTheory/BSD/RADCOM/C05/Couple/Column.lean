/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Paths
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Kernel
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd

/-!
# Column errors

Fix the anchor and a target Q in one kind. At each width of the
other kind take the direct sum of the two spaces of column sections.
At each point F their evaluations give a difference map into a common
target, after transporting the first evaluation to Q.

Test agreement by taking the joint kernel at a rich set of points.
The error cut at F is the image of this kernel under the difference map at F.
A single sufficiently large sample point bounds the kernel by the size of the
first column. Global sections embed into the kernel at every point.

These error cuts are compatible with refinement and wall multiplication.
Their lengths are bounded by the deficit in sections for the empty face.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open OAI.NumberTheory.HeckeWeil.AR Sheet Couple
open scoped Classical

variable {k : Kinds} {L : Slot k}
  {F G P Q : Face} {A : HMat ℕ} {c : Bool}

variable {T : Tower} {C : Sheet}
  {W : Grid T C} {m : ℝ}

public structure Shape.Rich (s : Shape k) (M : Face → Prop) : Prop where
  point {F : Face} : M F → s.Point F
  large {A : HMat ℕ} : s.Valid false A → ∃ F, M F ∧ A ≤ F.cost

namespace Grid

local notation "D" => L.shape.part c
local notation "D'" => L.shape.part (!c)
local notation "I₀" => Shape.I (L.shape.part c)
local notation "I₁" => Shape.I (L.shape.part (!c))
local notation "Y₀" => L.axis (!c)
local notation "V" => W.sections L.shape

/-- A family of pointwise cuts of asymptotically negligible length. -/
public structure Ghost [C.Length] (W : Grid T C) (s : Shape k)
    (E : HMat ℕ → Face → C.Cut) : Prop where
  le {A : HMat ℕ} {F : Face} : s.Valid false A → s.Point F → E A F ≤ (W.X F A).full
  wall {A : HMat ℕ} {F : Face} {p : Wall ℤ}
    : s.Valid false A → s.Point F → s.Step false p → (W.d F p A).map (E A F) ≤ E (A + p.wt) F
  res {A : HMat ℕ} {F G : Face}
    : s.Valid false A → s.Point F → s.Point G → G.Refines F → (W.res F G A).map (E A F) = E A G
  small
    : ∀ ε > (0 : ℝ), ∃ B,
      s.Valid false B ∧ ∀ ⦃A F⦄, s.Valid false A → B ≤ A → s.Point F →
        len (E A F) ≤ ε * s.cap ∅ A

variable (W L Q c)

/-- Difference of two columns evaluated at F, transporting the first to Q. -/
def column (A : HMat ℕ) (F : Face) : C.Arr :=
  (W.trip L F (F ∪ Y₀) (F ∪ Q) A ⊚ (V).res Y₀ (F ∪ Y₀) A).copair
    (- (V).res Q (F ∪ Q) A)

local notation "diff" => W.column L Q c
local notation "pairSpace" => fun A => Grid.X V Y₀ A ⊞ Grid.X V Q A

/-- Pairs agreeing at the sample points. -/
def sample [Ambient C] (M : Face → Prop) (A : HMat ℕ) : C.Cut :=
  meets ((pairSpace) A).full (fun i : {i // M i} => (diff A i).ker)

variable {W L Q c}

variable [Ambient C] [T.Laws]

variable {p : Wall ℤ}

theorem IsGrid.d_res_node (g : W.IsGrid L.shape false m) (hf : L.shape.IsFace F)
    (hp : L.shape.Node P) (r : P.Refines F)
    (ha : L.shape.Valid false A) (hs : L.shape.Step false p) :
    W.d P p A ⊚ (V).res F P A = (V).res F P (A+p.wt) ⊚ (V).d F p A := by
  rw [← W.sections_d hp]
  exact (g.sections_regular.res_d hf hp.face r ha hs).symm

namespace Barred

variable (g : W.Barred L)
include g

theorem d_trip (r : L.Ride F P Q A) (s : L.Ride F P Q (A+p.wt)) (hs : L.shape.Step false p) :
    W.d Q p A ⊚ W.trip L F P Q A = W.trip L F P Q (A+p.wt) ⊚ W.d P p A := by
  refine g.port_test r.toPort (g.trip_on r).src ((g.wall r.point.node).on r.valid hs).src ?_
  rw [Arr.comp_assoc, g.trip_port r.toPort r.target.face r.refines',
    g.d_res_node r.face r.target.node r.refines' r.valid hs, Arr.comp_assoc,
    g.d_res_node r.face r.point.node r.refines r.valid hs, ← Arr.comp_assoc,
    g.trip_port s.toPort s.target.face s.refines']

variable (q : (L.shape.part (!c)).Point Q)
include q

omit [T.Laws] in
theorem bar_ride (ha : (D).Valid false A) (hf : (D).Point F) :
    L.Ride F (F ∪ Y₀) (F ∪ Q) (A+I₁) :=
  ⟨g.ind.bar_port hf ha, hf.parts q, .of_subset Finset.subset_union_left⟩

theorem components (ha : (D).Valid false A) (hf : (D).Point F) :
    (W.trip L F (F ∪ Y₀) (F ∪ Q) (A+I₁) ⊚ (V).res Y₀ (F ∪ Y₀) (A+I₁)
        :ₒ (V).X Y₀ (A+I₁) ⟶ W.X (F ∪ Q) (A+I₁)) ∧
    ((V).res Q (F ∪ Q) (A+I₁) :ₒ (V).X Q (A+I₁) ⟶ W.X (F ∪ Q) (A+I₁)) := by
  have r := g.bar_ride q ha hf
  exact ⟨(g.trip_on r).comp (g.res_node (g.ind.axis_port _).face r.point.node
      (.of_subset Finset.subset_union_right) r.valid),
    g.res_node (q.face.mono_fits (Shape.part_fits ..)) r.target.node
      (.of_subset Finset.subset_union_right) r.valid⟩

theorem col_on (ha : (D).Valid false A) (hf : (D).Point F) :
    diff (A+I₁) F :ₒ (pairSpace) (A+I₁) ⟶ W.X (F ∪ Q) (A+I₁) :=
  (g.components q ha hf).1.copair (g.components q ha hf).2.neg

theorem col_res (ha : (D).Valid false A) (hf : (D).Point F)
    (hg : (D).Point G) (h : G.Refines F) :
    W.res (F ∪ Q) (G ∪ Q) (A+I₁) ⊚ diff (A+I₁) F = diff (A+I₁) G := by
  have r := g.bar_ride q ha hf
  have s := g.bar_ride q ha hg
  obtain ⟨l,v⟩ := g.components q ha hf
  rw [column, Arr.comp_copair _ (l.tgt.trans v.neg.tgt.symm), Arr.comp_neg,
    ← Arr.comp_assoc, g.res_trip r.toPort r.target.node r.refines'
      s.toPort s.target.node s.refines' h (h.union (.refl _)) (h.union (.refl _)),
    Arr.comp_assoc, (g.isLimit (g.ind.axis_port _).face r.valid).res
      ⟨r.point.node, .of_subset Finset.subset_union_right⟩
      ⟨s.point.node, .of_subset Finset.subset_union_right⟩ (h.union (.refl _)),
    (g.isLimit (q.face.mono_fits (Shape.part_fits ..)) r.valid).res
      ⟨r.target.node, .of_subset Finset.subset_union_right⟩
      ⟨s.target.node, .of_subset Finset.subset_union_right⟩ (h.union (.refl _))]
  rfl

theorem col_d (ha : (D).Valid false A) (hs : (D).Step false p) :
    ∃ v, (v :ₒ (pairSpace) (A+I₁) ⟶ (pairSpace) (A+p.wt+I₁)) ∧
      ∀ ⦃F⦄, (D).Point F →
        W.d (F ∪ Q) p (A+I₁) ⊚ diff (A+I₁) F = diff (A+p.wt+I₁) F ⊚ v := by
  have hs' := hs.mono_fits (L.shape.part_fits c)
  have dmem {G} (hg : L.shape.IsFace G) :
      (V).d G p (A+I₁) :ₒ (V).X G (A+I₁) ⟶ (V).X G (A+p.wt+I₁) := by
    rw [add_right_comm A p.wt]
    exact ((g.sections_regular.wall hg).on (ha.add_parts ((D').valid_self _)) hs')
  have l := dmem (g.ind.axis_port (!c)).face
  have v := dmem (q.face.mono_fits (Shape.part_fits ..))
  refine ⟨_,l.plus v,fun F hf => ?_⟩
  have r := g.bar_ride q ha hf
  have s := g.bar_ride q (ha.add hs.valid_wt) hf
  obtain ⟨u,w⟩ := g.components q ha hf
  obtain ⟨u',w'⟩ := g.components q (ha.add hs.valid_wt) hf
  rw [column, Arr.comp_copair _ (u.tgt.trans w.neg.tgt.symm), Arr.comp_neg, column,
    Arr.copair_plus (l.tgt.trans u'.src.symm) (v.tgt.trans w'.neg.src.symm), Arr.neg_comp]
  rw [add_right_comm A p.wt] at s ⊢
  rw [← Arr.comp_assoc, g.d_trip r s hs', Arr.comp_assoc,
    g.d_res_node (g.ind.axis_port _).face r.point.node
      (.of_subset Finset.subset_union_right) r.valid hs', Arr.comp_assoc,
    g.d_res_node (q.face.mono_fits (Shape.part_fits ..)) r.target.node
      (.of_subset Finset.subset_union_right) r.valid hs']

theorem col_zip (ha : (D).Valid false A) (hf : (D).Point F) (x y) :
    diff (A+I₁) F (((V).X Y₀ (A+I₁)).zip ((V).X Q (A+I₁)) x y) =
      W.trip L F (F ∪ Y₀) (F ∪ Q) (A+I₁) ((V).res Y₀ (F ∪ Y₀) (A+I₁) x) -
        (V).res Q (F ∪ Q) (A+I₁) y := by
  obtain ⟨l,r⟩ := g.components q ha hf
  rw [column, Arr.copair_zip l.src r.neg.src (l.tgt.trans r.neg.tgt.symm), Arr.neg_apply,
    Arr.comp_apply, sub_eq_add_neg]

variable {M : Face → Prop}

local notation "sampleKer" => W.sample L Q c M

theorem column_bound (rich : (D).Rich M) (ha : (D).Valid false A) (hf : (D).Point F) :
    len ((diff (A+I₁) F).map (sampleKer (A+I₁))) + W.vol L.shape ∅ (A+I₁) ≤
      W.massAt L * (D).cap ∅ A := by
  obtain ⟨P,pm,hp⟩ := rich.large ha
  have big : (D).Large ∅ P A :=
    ⟨rich.point pm, Finset.empty_subset _, .of_le hp⟩
  have base := g.ind.axis_port (!c)
  have hb := (D').valid_self false
  have hab := ha.add_parts hb
  have big₀ := big.parts (g.ind.axis_critical _).large
  have big₁ := big.parts (q.critical hb).large
  rw [Finset.empty_union] at big₀ big₁
  have on := g.sections_regular.res_on L.shape.face_empty base.face
    (Face.refines_empty _) hab
  have mono := g.res_mono_sub big₀ hab base.face
    (Face.refines_empty _) (.of_subset Finset.subset_union_right)
  have rk : ((V).X Y₀ (A+I₁)).rk = W.massAt L * (D).cap ∅ A := by
    change W.vol L.shape Y₀ (A+I₁) = _
    rw [g.full base.face base.ortho hab]
    have e := (D).face_empty.cap_parts (g.ind.axis_point _).face ha hb
    rw [Finset.empty_union, ← (g.ind.axis_critical _).cap_eq,
      (D').cap_empty_self, mul_one] at e
    rw [e]
  -- At a large sample point the second summand already injects.
  have hi : len (sampleKer (A+I₁)) ≤ ((V).X Y₀ (A+I₁)).rk := by
    obtain ⟨l,r⟩ := g.components q ha (rich.point pm)
    have h := (diff (A+I₁) P).len_add_ker
    rw [(g.col_on q ha (rich.point pm)).src, Ob.rk_plus] at h
    have low : ((V).X Q (A+I₁)).rk ≤ len (diff (A+I₁) P) := by
      rw [← Arr.len_im, column, Arr.im_copair (l.tgt.trans r.neg.tgt.symm), Arr.im_neg,
        ← r.src, ← (g.res_mono big₁ hab).len_eq, ← Arr.len_im]
      exact len_mono le_sup_right
    apply (len_mono (meets_le _ _ (⟨P,pm⟩ : {i // M i}))).trans
    linarith only [h,low]
  -- Global sections embed into the common kernel, including the point under test.
  have r := g.sections_regular.res_on L.shape.face_empty (q.face.mono_fits (Shape.part_fits ..))
    (Face.refines_empty _) hab
  let u := ((V).res ∅ Y₀ (A+I₁)).pair ((V).res ∅ Q (A+I₁))
  have same {G} (hg : (D).Point G) : u.im ≤ (diff (A+I₁) G).ker := by
    rintro _ ⟨x,_,rfl⟩
    have t := g.bar_ride q ha hg
    rw [Arr.mem_ker, (g.col_on q ha hg).src]
    refine ⟨(on.pair r).apply_mem x, ?_⟩
    unfold u
    rw [on.pair_apply r, g.col_zip q ha hg, ← Arr.comp_apply, ← Arr.comp_apply,
      ← Arr.comp_apply, Arr.comp_assoc,
      g.sections_regular.res_trans L.shape.face_empty base.face t.point.face
        (Face.refines_empty _) (.of_subset Finset.subset_union_right) t.valid,
      g.sections_regular.res_trans L.shape.face_empty (q.face.mono_fits (Shape.part_fits ..))
        t.target.face (Face.refines_empty _) (.of_subset Finset.subset_union_right) t.valid,
      g.trip_res t.toPort t.target.face t.refines' L.shape.face_empty
        (Face.refines_empty _), sub_self]
  have ag : u.im ≤ sampleKer (A+I₁) :=
    le_meets (by rintro _ ⟨x, _, rfl⟩; exact (on.pair r).apply_mem x)
      (fun i => same (rich.point i.2))
  have dims := (diff (A+I₁) F).len_map_add (U := sampleKer (A+I₁))
    (by rw [(g.col_on q ha hf).src]; exact meets_le_self ..)
  rw [← rk, vol, ← (on.pair r).src, ← (mono.pair_left _).len_eq, ← Arr.len_im]
  exact (add_le_add le_rfl (len_mono (le_inf ag (same hf)))).trans (dims.le.trans hi)

public theorem exists_column (rich : (D).Rich M)
    (small : ∀ ε > (0 : ℝ), ∃ B, (D).Valid false B ∧
      ∀ ⦃A⦄, (D).Valid false A → B ≤ A →
        W.massAt L * (D).cap ∅ A - W.vol L.shape ∅ (A+I₁) ≤ ε * (D).cap ∅ A) :
    ∃ E, (W.freeze Q I₁).Ghost (D) E ∧
       ∀ ⦃x F⦄, (∀ ⦃G⦄, M G → W.path L c (G ∪ Q) x = W.path L (!c) (G ∪ Q) x) →
         (D).Point F → W.path L c (F ∪ Q) x - W.path L (!c) (F ∪ Q) x ∈ E I₀ F := by
  refine ⟨fun A F => (diff (A+I₁) F).map (sampleKer (A+I₁)), ⟨?_,?_,?_,?_⟩, ?_⟩
  · intro A F ha hf
    rw [freeze_X, Finset.union_comm, add_comm I₁, ← (g.col_on q ha hf).tgt]
    exact Arr.map_le_full ..
  · intro A F p ha hf hs
    obtain ⟨v,hv,e⟩ := g.col_d q ha hs
    rw [freeze_d, Finset.union_comm, add_comm I₁, ← Arr.map_comp, e hf, Arr.map_comp]
    apply Arr.map_mono
    refine le_meets (hv.tgt ▸ v.map_le_full _) fun i => ?_
    have h := rich.point i.2
    rw [Arr.map_le_iff_le_comap (by rw [hv.src]; exact meets_le_self ..),
      ← Arr.ker_comp (hv.tgt.trans (g.col_on q (ha.add hs.valid_wt) h).src.symm), ← e h]
    exact (meets_le _ _ i).trans (Arr.ker_le_ker_comp ..)
  · intro A F G ha hf hg h
    rw [freeze_res, Finset.union_comm Q, Finset.union_comm Q, add_comm,
      ← Arr.map_comp, g.col_res q ha hf hg h]
  · intro ε he
    obtain ⟨_,hb,h⟩ := small ε he
    exact ⟨_,hb,fun _ _ ha le hf => (le_sub_iff_add_le.mpr
      (g.column_bound q rich ha hf)).trans (h ha le)⟩
  · intro x F h hf
    let a := (V).res Y₀ L.anchor L.width
    let b := (V).res Q (Q ∪ L.axis c) L.width
    let z := ((V).X Y₀ (I₀+I₁)).zip ((V).X Q (I₀+I₁)) (a.inv x)
      (b.inv (W.trip L (L.axis c) L.anchor (Q ∪ L.axis c) L.width x))
    have seed {G} (hg : (D).Point G) :
        diff (I₀+I₁) G z = W.path L c (G ∪ Q) x - W.path L (!c) (G ∪ Q) x := by
      unfold z path Slot.via
      rw [g.col_zip q ((D).valid_self _) hg, Bool.not_not, hg.face.parts_left q.face,
        hg.face.parts_right q.face, ← Shape.I_add, Shape.part_add_part_not]
      rfl
    refine ⟨z, ?_, seed hf⟩
    apply (Ob.mem_meets_of_honest ..).mpr
    refine ⟨Ob.zip_mem .., fun i => ?_⟩
    rw [Arr.mem_ker, (g.col_on q ((D).valid_self _) (rich.point i.2)).src,
      seed (rich.point i.2), h i.2, sub_self]
    exact ⟨Ob.zip_mem ..,rfl⟩

end Barred
end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
