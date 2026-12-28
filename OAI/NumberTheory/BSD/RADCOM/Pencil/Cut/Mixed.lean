/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Midpoint
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Rank
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {T : Tower} {C : Sheet} {F : Pen T C} {ℓ : C.LocLen}
variable {u d : HMat ℕ} {s t : T.A}

section Row

variable {X : C.Cut}

lemma LexAt.row_rank (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) :
    ℓ ((F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) X X))
    + ℓ ((F.obj (u+d)).box (F.obj (u+d)) X X ⊓ (F.col u d s t).im) = 2 * ℓ X := by
  rw [h.exact.eq, ℓ.map _ (hl.box hl ..) (by rw [src_row]; exact Ob.box_le_full ..),
    ℓ.box hl hx hl hx, two_mul]

lemma LexAt.row_rank_le (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) (hu : ℓ.Local (F.obj u).full) :
    2 * ℓ X ≤ ℓ ((F.row u d s t).map ((F.obj (u+d)).box (F.obj (u+d)) X X))
    + ℓ.obj (F.obj u) := by
  have hsrc : ℓ.Local (F.col u d s t).src.full := by simpa using hu
  rw [← h.row_rank hl hx, ← F.src_col u d s t, ← ℓ.arr_of_mono h.mono hsrc]
  exact add_le_add le_rfl (ℓ.mono hsrc.im inf_le_right)

lemma LexAt.row_rank_eq (h : F.LexAt u d s t) (hl : ℓ.Local X)
    (hx : X ≤ (F.obj (u+d)).full) (hu : ℓ.Local (F.obj u).full)
    (hs : (F.map u (u+d) s).im ≤ X) (ht : (F.map u (u+d) t).im ≤ X) :
    ℓ ((F.map (u+d) (u+d+d) s).map X ⊔ (F.map (u+d) (u+d+d) t).map X)
    + ℓ.obj (F.obj u) = 2 * ℓ X := by
  have hsrc : ℓ.Local (F.col u d s t).src.full := by simpa using hu
  have hbox : (F.col u d s t).im ≤ (F.obj (u+d)).box (F.obj (u+d)) X X := by
    rw [Arr.im, Arr.map_le_iff_le_comap le_rfl, comap_col_box, src_col]
    apply le_inf
    · simpa using (Arr.map_le_iff_le_comap le_rfl).mp hs
    · simpa using (Arr.map_le_iff_le_comap le_rfl).mp ht
  rw [← h.row_rank hl hx, ← F.src_col u d s t, ← ℓ.arr_of_mono h.mono hsrc,
    map_row_box, inf_eq_right.mpr hbox]
  rfl

end Row

section Amplify

/-- A shifted stable cut containing the two images. -/
private structure Wide (F : Pen T C) (d : HMat ℕ) (s t : T.A) (X : HMat ℕ → C.Cut) : Prop where
  on_ : d.On F.supp
  step : d.Step
  pen : T.Pencil d s t
  stable : ((F.shift d).over F.dom).Stable X
  left {u : HMat ℕ} : u ∈ F.dom → (F.map u (u + d) s).im ≤ X u
  right {u : HMat ℕ} : u ∈ F.dom → (F.map u (u + d) t).im ≤ X u

variable {X : HMat ℕ → C.Cut}

private lemma Wide.mono [Steps] [T.Laws]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (X u)) F.dom := by
  have hD : F.dom ⊆ (F.shift d).dom :=
    fun _ hu => ⟨hf.width hu, hf.add_step hu h.on_ h.step⟩
  exact h.stable.rank_mono ((hf.shift d).over hD hf.toDomain).toSeparated
    ((hl.slice F.supp d).over hD)

/-- The two section images are stable on the doubled shift. Their sum
contains the images of the squares and satisfies the row rank identity. -/
private lemma Wide.double [T.BasicLaws]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    ∃ Y, Wide F (d+d) (s^2) (t^2) Y ∧ ∀ u ∈ F.dom,
      ℓ (Y u) + ℓ.obj (F.obj u) = 2 * ℓ (X u) := by
  let image (a : T.A) (u : HMat ℕ) := (F.map (u + d) (u + d + d) a).map (X u)
  have next {u} (hu : u ∈ F.dom) := hf.add_step hu h.on_ h.step
  have stable {a} (ha : a ∈ T.H d) :
      ((F.shift (d + d)).over F.dom).Stable (image a) := by
    refine h.stable.map (fun _ hu => hu) (a := fun u => F.map (u + d) (u + d + d) a) ?_
    constructor
    · intro u _
      rw [over_obj, over_obj, slice_obj, slice_obj, ← add_assoc]
      exact F.map_on ..
    · intro u v w hu hv hw
      rw [over_map, over_map, slice_map, slice_map, ← add_assoc, ← add_assoc]
      exact hf.map_square (next hu) (next (next hu)) (next hv) (next (next hv))
        (by simpa using ha) (T.mem_shift hw d) (by simp)
  have square {a} (ha : a ∈ T.H d) {u} (hu : u ∈ F.dom)
      (hin : (F.map u (u + d) a).im ≤ X u) :
      (F.map u (u + (d + d)) (a ^ 2)).im ≤ image a u := by
    have mem (v) : a ∈ T.H (v + d - v) := by simpa using ha
    rw [← add_assoc, sq, ← hf.map_comp hu (next hu) (next (next hu)) (mem _) (mem _),
      Arr.im_comp]
    exact Arr.map_mono _ hin
  refine ⟨image s ⊔ image t, ?_, ?_⟩
  · exact {
      on_ := h.on_.add h.on_
      step := by simpa only [two_smul] using h.step.nsmul 2
      pen := by simpa only [two_smul] using h.pen.pow 2
      stable := (stable h.pen.left).sup (stable h.pen.right)
      left := fun hu => le_sup_of_le_left (square h.pen.left hu (h.left hu))
      right := fun hu => le_sup_of_le_right (square h.pen.right hu (h.right hu)) }
  · intro u hu
    exact (hf.lexAt hu h.on_ h.step h.pen).row_rank_eq
      ((hl (next hu)).of_le (h.stable.le hu)) (h.stable.le hu) (hl hu) (h.left hu) (h.right hu)

private lemma Wide.diff_mono [T.Laws] [Steps]
    (h : Wide F d s t X) (hf : F.Lex) (hl : F.IsLocal ℓ) :
    MonotoneOn (fun u => ℓ (X u) - ℓ.obj (F.obj u)) F.dom := by
  intro u hu v hv huv
  suffices ℓ (X u) - ℓ (X v) ≤ ℓ.obj (F.obj u) - ℓ.obj (F.obj v) by linarith only [this]
  refine le_of_double (P := fun Y => ∃ d s t, Wide F d s t Y)
    (f := fun Y => ℓ (Y u) - ℓ (Y v)) (B := 0) ?_ ?_ ⟨d, s, t, h⟩
  · rintro Y ⟨_, _, _, w⟩
    exact sub_nonpos.mpr (w.mono hf hl hu hv huv)
  · rintro Y ⟨_, _, _, w⟩
    obtain ⟨Z, hZ, e⟩ := w.double hf hl
    exact ⟨Z, ⟨_, _, _, hZ⟩, by linarith only [e u hu, e v hv]⟩

end Amplify

lemma Lex.diff_mono [T.Laws] [Steps] (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hon : d.On F.supp) (hd : d.Step) :
    MonotoneOn (fun u => ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)) F.dom := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hw : Wide F d s t (fun u => (F.obj (u+d)).full) := by
    refine ⟨hon, hd, hp, ((F.shift d).over F.dom).stable_full, ?_, ?_⟩
    · intro u _
      simpa using (F.map u (u + d) s).im_le_full
    · intro u _
      simpa using (F.map u (u + d) t).im_le_full
  exact hw.diff_mono hf hl

lemma LexCut.diff_mono [C.Reg] [T.Laws] [Steps] {X : HMat ℕ → C.Cut}
    (h : F.LexCut X) (hf : F.Lex) (hl : F.IsLocal ℓ)
    (hon : d.On F.supp) (hd : d.Step) :
    MonotoneOn (fun u => ℓ (X (u+d)) - ℓ (X u)) F.dom := by
  intro u hu v hv huv
  dsimp
  rw [← hl.rank_sub h.toStable hu, ← hl.rank_sub h.toStable hv,
    ← hl.rank_sub h.toStable (hf.add_step hu hon hd),
    ← hl.rank_sub h.toStable (hf.add_step hv hon hd)]
  exact (h.sub hf).diff_mono (hl.sub X) hon hd hu hv huv

/-- For a merely stable cut, the failure of the middle convexity inequality
is bounded in terms of ambient rank at the left endpoint. -/
lemma Stable.twice_le [T.Laws] {X : HMat ℕ → C.Cut}
    (h : F.Stable X) (hf : F.Lex) (hl : F.IsLocal ℓ) (hu : u ∈ F.dom)
    (hon : d.On F.supp) (hd : d.Step) :
    2 * ℓ (X (u+d)) ≤ ℓ (X (u+d+d)) + ℓ.obj (F.obj u) := by
  obtain ⟨s,t,hp⟩ := T.exists_pencil hd
  have hv := hf.add_step hu hon hd
  have hw := hf.add_step hv hon hd
  exact ((hf.lexAt hu hon hd hp).row_rank_le (hl.cut h hv) (h.le hv) (hl hu)).trans
    (add_le_add (ℓ.mono (hl.cut h hw) (h.map_row hv hw hp)) le_rfl)

namespace HomOn

variable
  [T.Laws]
  {G : Pen T C} {a : HMat ℕ → C.Arr}
  (ha : F.HomOn G a F.dom) (hD : F.dom = G.dom) (hs : F.supp = G.supp)
  (hf : F.Ex) (hg : G.Lex) (hl : F.IsLocal ℓ) (hm : G.IsLocal ℓ)
include ha hD hs hf hg hl hm

variable [Steps] [C.Reg] {v : HMat ℕ}

lemma image_diff_le
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (huv : u ≤ v)
    (hon : d.On F.supp) (hd : d.Step) :
    ℓ.arr (a (u+d)) - ℓ.obj (G.obj u) ≤ ℓ.arr (a (v+d)) - ℓ.arr (a v) := by
  have ha' : F.HomOn G a G.dom := hD ▸ ha
  suffices ℓ.arr (a (u + d)) - ℓ.arr (a (v + d)) ≤ ℓ.obj (G.obj u) - ℓ.arr (a v) by
    linarith only [this]
  refine le_of_double (P := fun d : HMat ℕ => d.On F.supp ∧ d.Step)
    (f := fun d => ℓ.arr (a (u + d)) - ℓ.arr (a (v + d))) (B := 0) ?_ ?_ ⟨hon, hd⟩
  · rintro d ⟨on_, step⟩
    exact sub_nonpos.mpr (ha'.stable_im.rank_mono hg.toSeparated hm
      (hD.subset (hf.add_step hu on_ step)) (hD.subset (hf.add_step hv on_ step))
      (add_le_add huv le_rfl))
  · rintro d ⟨on_, step⟩
    refine ⟨d + d, ⟨on_.add on_, by simpa only [two_smul] using step.nsmul 2⟩, ?_⟩
    have h₁ : 2 * ℓ.arr (a (u + d)) ≤ ℓ.arr (a (u + d + d)) + ℓ.obj (G.obj u) :=
      ha'.stable_im.twice_le hg hm (hD.subset hu) (hs ▸ on_) step
    have h₂ := ha.image_concave hf hg.toSeparated hD.subset hl hv on_ step
    rw [← add_assoc, ← add_assoc]
    linarith only [h₁, h₂]

/-- Defect estimate for kernels of natural transformations. We control the second
difference in a step direction by the increase in the source's first difference
upon passing from any lower width, plus target rank there. -/
lemma ker_defect_le
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (huv : u ≤ v)
    (hon : d.On F.supp) (hd : d.Step) :
    ℓ (a v).ker + ℓ (a (v+d+d)).ker - 2 * ℓ (a (v+d)).ker ≤
      (ℓ.obj (F.obj (v+d)) - ℓ.obj (F.obj v)) -
      (ℓ.obj (F.obj (u+d)) - ℓ.obj (F.obj u)) + ℓ.obj (G.obj u) := by
  have hk := (ha.lexCut_ker hg.toSeparated hD.subset).diff_mono
    hf.toLex hl hon hd hu hv huv
  dsimp only at hk
  have hv' := hf.add_step hv hon hd
  have hi := ha.image_diff_le hD hs hf hg hl hm hu hv'
    (huv.trans (le_add_of_nonneg_right hd.nonneg)) hon hd
  rw [ha.image_rank hl (hf.add_step hu hon hd),
    ha.image_rank hl (hf.add_step hv' hon hd), ha.image_rank hl hv'] at hi
  linarith only [hi, hk, hf.rank_affine hl hv hon hd,
    hl.cut_le (ha.lexCut_ker hg.toSeparated hD.subset).toStable hu]

end HomOn
end OAI.NumberTheory.BSD.RADCOM.Pen
