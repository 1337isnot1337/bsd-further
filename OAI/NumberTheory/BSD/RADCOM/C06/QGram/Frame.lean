/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Rows
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.FourPath
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Decompose

/-!
# Casimir identity on a frame

A frame is two sets of four fresh test edges, both labelled by the same orthonormal basis.
`volume` writes a product of two brackets as a sum over four fresh edges `e k`, each multiplied
by a signed path through the other three. `edge_eq_tri` reads one edge as such a path, so
`arc_ind` can replace an edge by another with the same label and colors. `Frame.casimir`
combines these to give a sum over pairs of single edges.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

open scoped Quaternion RealInnerProductSpace
open Finset
open QMat (unitRow)

/-- Equality of quaternions by all fresh edge probes in given colors. -/
public lemma edge_probe (s : Finset ℕ) (c d : Color) {x y : ℍ}
    (h : ∀ e : Edge, Disjoint s e.supp → c = color e.a → d = color e.b →
      -2 * (e.q * x).re = -2 * (e.q * y).re) : x = y := by
  suffices ∀ i, ⟪qb i, x⟫ = ⟪qb i, y⟫ by
    rw [← qb.sum_repr' x, ← qb.sum_repr' y]
    simp only [this]
  intro i
  obtain ⟨e,he,ha,hb,hq⟩ := exists_edge s c d (q := star (qb i))
    (by rw [norm_star, qb.orthonormal.1])
  rw [real_inner_quat_def', real_inner_quat_def', ← hq]
  exact mul_left_cancel₀ (by norm_num : (-2:ℝ) ≠ 0) (h e he ha.symm hb.symm)

namespace QProof

@[expose] public section

/-- Two sets of four mutually fresh test edges with orthonormal labels. -/
structure Frame (s : Finset ℕ) (c d : Color) (q : Fin 4 → ℍ) where
  fam : Bool × Fin 4 → Edge
  fresh : FreshFamily s fam
  tail k : color (fam k).a = c
  head k : color (fam k).b = d
  label k : (fam k).q = q k.2
  orth : Orthonormal ℝ q

end

variable {s t : Finset ℕ} {c d : Color} {q : Fin 4 → ℍ}

public lemma exists_frame (s : Finset ℕ) (c d : Color) (ho : Orthonormal ℝ q) :
    Nonempty (Frame s c d q) := by
  obtain ⟨fam,hf,ha,hb,hq⟩ := exists_edges s (fun _ => c) (fun _ => d)
    (q := fun k : Bool × Fin 4 => q k.2) (fun k => ho.1 _)
  exact ⟨fam,hf,ha,hb,hq,ho⟩

namespace Frame
variable (F : Frame s c d q)

@[expose] public section

def e (i) := F.fam (false, i)
def f (i) := F.fam (true, i)

lemma de (i) : Disjoint s (F.e i).supp := F.fresh.disjoint _
lemma df (i) : Disjoint s (F.f i).supp := F.fresh.disjoint _
lemma cross (i j) : Disjoint (F.e i).supp (F.f j).supp :=
  F.fresh.pair (by simp : (false,i) ≠ (true,j))

lemma ea (i) : color (F.e i).a = c := F.tail _
lemma eb (i) : color (F.e i).b = d := F.head _
lemma fa (i) : color (F.f i).a = c := F.tail _
lemma fb (i) : color (F.f i).b = d := F.head _
lemma eq (i) : (F.e i).q = q i := F.label _
lemma fq (i) : (F.f i).q = q i := F.label _

def mono (h : t ⊆ s) : Frame t c d q where
  fam := F.fam
  fresh := F.fresh.mono h
  tail := F.tail
  head := F.head
  label := F.label
  orth := F.orth

end
end Frame

local notation "Op" => DiffOp (HMat ℕ)

@[expose]
public def arc (x y : QRow ℕ) (e : Edge) : Op := bra x (unitRow e.a) * bra y (unitRow e.b)

public lemma arc_on {x y : QRow ℕ} (hx : x.Cols s) (hy : y.Cols s)
    (e : Edge) : (arc x y e).On (s ∪ e.supp) :=
  .mul (bra_on (hx.mono subset_union_left) (QMat.cols_unitRow (mem_union_right _ e.a_mem)))
    (bra_on (hy.mono subset_union_left) (QMat.cols_unitRow (mem_union_right _ e.b_mem)))

variable {J P : PSys} {W : HMat ℕ}

public lemma moment_two (hj : Test J) {e f g : Edge} (hd : Disjoint e.supp f.supp)
    (hr : e.Reads g) (ha : color g.a = color f.a) (hb : color g.b = color f.b) :
    (arc (unitRow g.a) (unitRow g.b) f • J {e,f}) 0 = -2 * ⟪f.q,g.q⟫ := by
  rw [real_inner_quat_def', ← Edge.rev_q,
    ← hj.two hd hr f.reads_rev hb ha.symm, Edge.rev_a, Edge.rev_b,
    br_comm f.a, mul_comm (br g.b _)]
  rfl

variable {x x' y y' : QRow ℕ}

/-- The two rows of an edge. -/
def ends (e : Edge) : QRow ℕ × QRow ℕ := (unitRow e.a, unitRow e.b)

lemma pair_on {a b : QRow ℕ × QRow ℕ} (ha : a.1.Cols t ∧ a.2.Cols t)
    (hb : b.1.Cols t ∧ b.2.Cols t) : (FourPath.pair bra bra a b).On t :=
  .mul (bra_on ha.1 hb.1) (bra_on ha.2 hb.2)

lemma word_on {a b e : QRow ℕ × QRow ℕ} (hx : x.Cols t) (hy : y.Cols t)
    (ha : a.1.Cols t ∧ a.2.Cols t) (hb : b.1.Cols t ∧ b.2.Cols t) (he : e.1.Cols t ∧ e.2.Cols t) :
    (FourPath.word bra bra x y a b e).On t :=
  .mul (.mul (.mul (bra_on hx ha.1) (bra_on ha.2 hb.2)) (bra_on hb.1 he.1)) (bra_on he.2 hy)

lemma ends_cols {e : Edge} (h : e.supp ⊆ t) : (ends e).1.Cols t ∧ (ends e).2.Cols t :=
  ⟨QMat.cols_unitRow (h e.a_mem), QMat.cols_unitRow (h e.b_mem)⟩

variable {e : Fin 4 → Edge}

/-- The signed path from `x` to `y` through the three edges other than `k`. -/
def tri (e : Fin 4 → Edge) (x y : QRow ℕ) (k : Fin 4) : Op :=
  let w := fun i j k => FourPath.word bra bra x y (ends (e i)) (ends (e j)) (ends (e k))
  ![-w 1 2 3, w 0 2 3, -w 0 1 3, w 0 1 2] k

lemma tri_on (hx : x.Cols s) (hy : y.Cols s) (k) :
    (tri e x y k).On (s ∪ footprint (({k}ᶜ : Finset _).image e)) := by
  have h (i) (hi : i ∈ ({k}ᶜ : Finset _)) := ends_cols
    ((supp_subset (mem_image_of_mem e hi)).trans (subset_union_right (s₁ := s)))
  have w {i j l} (hi hj hl) := word_on (hx.mono subset_union_left) (hy.mono subset_union_left)
    (h i hi) (h j hj) (h l hl)
  fin_cases k <;> first
    | exact w (by decide) (by decide) (by decide)
    | exact (w (by decide) (by decide) (by decide)).neg

/-- Two different test edges have orthogonal labels, so their pairing contributes nothing. -/
lemma pair_zero (ht : Tensorial J s P) (hj : Test J) (hw : W.On s) (hf : FreshFamily s e)
    (ha : ∀ i, color (e i).a = c) (hb : ∀ i, color (e i).b = d) (hq : ∀ i, (e i).q = qb i)
    {i j : Fin 4} (hij : i ≠ j) {A : Op} (hA : A.On (s ∪ footprint (({i,j}ᶜ : Finset _).image e))) :
    ((FourPath.pair bra bra (ends (e i)) (ends (e j)) * A) • P (univ.image e)) W = 0 := by
  have hu : univ.image e = ({i,j}ᶜ : Finset _).image e ∪ {e i, e j} := by
    rw [← union_compl ({i,j} : Finset (Fin 4)), image_union, union_comm]; simp
  have hp : (FourPath.pair bra bra (ends (e i)) (ends (e j)) • J {e i, e j}) 0 = 0 :=
    (moment_two hj (hf.pair hij) (e i).reads_self ((ha i).trans (ha j).symm)
      ((hb i).trans (hb j).symm)).trans (by rw [hq, hq, qb.orthonormal.2 hij.symm, mul_zero])
  have hr : Fresh (s ∪ footprint (({i,j}ᶜ : Finset _).image e)) {e i, e j} := by
    have := hf.image {i,j}
    rw [image_insert, image_singleton] at this
    refine Fresh.old_union.mpr ⟨this, this.batch, ?_⟩
    simpa using hf.sep (disjoint_compl_left (a := ({i,j} : Finset (Fin 4))))
  rw [mul_comm, hu, ← add_zero W, ht.split_op (hf.image _) hr hA
    (pair_on (ends_cols (supp_subset (by simp))) (ends_cols (supp_subset (by simp))))
    (hw.mono subset_union_left) (HMat.on_zero _), hp, mul_zero]

/-- Four fresh edges labelled `1, i, j, k` see a pairing as an alternating sum of paths.
The two four-edge loops in `FourPath.total` have moments `2` and `-2`; its `pair` terms vanish. -/
theorem volume (ht : Tensorial J s P) (hj : Test J) (hw : W.On s)
    (hf : FreshFamily s e) (ha : ∀ i, color (e i).a = c) (hb : ∀ i, color (e i).b = d)
    (hq : ∀ i, (e i).q = qb i) (hx : x.RealRay c s) (hx' : x'.RealRay c s)
    (hy : y.RealRay d s) (hy' : y'.RealRay d s) :
    -2 * ((bra x x' * bra y' y) • P ∅) W =
      ((∑ k, arc x' y' (e k) * tri e x y k) • P (univ.image e)) W := by
  let read : Op →+ ℝ :=
    { toFun A := (A • P (univ.image e)) W
      map_add' _ _ := by simp [add_smul]
      map_zero' := by simp }
  have hp := ht.shell (hf.image univ)
  have pl (c : Color) : FourPath.PluckerAt (P (univ.image e))
      (fun x y : {x : QRow ℕ // x.TintRay c} => bra x.1 y.1) :=
    fun x y z w => hp.plucker x.2 y.2 z.2 w.2
  have ta i : (unitRow (e i).a).TintRay c := (QMat.RealRay.unit' (e i).a_mem (ha i)).tint
  have tb i : (unitRow (e i).b).TintRay d := (QMat.RealRay.unit' (e i).b_mem (hb i)).tint
  let l i : {x : QRow ℕ // x.TintRay c} × {x : QRow ℕ // x.TintRay d} := (⟨_, ta i⟩, ⟨_, tb i⟩)
  have h := congrArg (fun p : Poly (HMat ℕ) => p W) ((pl c).total (pl d) (fun _ _ => bra_comm ..)
    (fun _ _ => bra_comm ..) ⟨x, hx.tint⟩ ⟨y, hy.tint⟩ (⟨x', hx'.tint⟩, ⟨y', hy'.tint⟩)
    (l 0) (l 1) (l 2) (l 3))
  let u : QRow ℕ × QRow ℕ := (x', y')
  let r := fun i j => FourPath.word bra bra x y u (ends (e i)) (ends (e j))
  let r' := fun i j => FourPath.word bra bra x y (ends (e i)) (ends (e j)) u
  let q := fun i j => FourPath.pair bra bra (ends (e i)) (ends (e j))
  let loop : Op := br (e 0).a (e 1).a * br (e 1).b (e 2).b * br (e 2).a (e 3).a * br (e 3).b (e 0).b
  let loop' : Op := br (e 0).b (e 1).b * br (e 1).a (e 2).a * br (e 2).b (e 3).b *
    br (e 3).a (e 0).a
  have k : read (loop * (bra x x' * bra y' y) - loop' * (bra x x' * bra y' y) +
      2 * (∑ k, arc x' y' (e k) * tri e x y k) +
      (q 0 1 * (r 2 3 - r' 2 3) - q 0 2 * (r 1 3 - r' 1 3) + q 0 3 * (r 1 2 - r' 1 2) -
        q 1 2 * (r 3 0 - r' 3 0) + q 1 3 * (r 2 0 - r' 2 0) - q 2 3 * (r 1 0 - r' 1 0))) = 0 := by
    refine Eq.trans (congrArg read ?_) (h.trans (by simp))
    simp [Fin.sum_univ_four, tri, arc, FourPath.total, loop, loop', q, r, r', u, l, FourPath.word,
      FourPath.pair, ends]
    ring
  have z {i j : Fin 4} (hij : i ≠ j) (a b : Fin 4) (h₁ : a ∈ ({i,j}ᶜ : Finset _))
      (h₂ : b ∈ ({i,j}ᶜ : Finset _)) : read (q i j * (r a b - r' a b)) = 0 := by
    have mono := subset_union_left (s₁ := s) (s₂ := footprint (({i,j}ᶜ : Finset _).image e))
    have hu := And.intro (hx'.cols.mono mono) (hy'.cols.mono mono)
    have he {k} (hk : k ∈ ({i,j}ᶜ : Finset _)) := ends_cols
      ((supp_subset (mem_image_of_mem e hk)).trans (subset_union_right (s₁ := s)))
    have w {a b c} := word_on (a := a) (b := b) (e := c) (hx.cols.mono mono) (hy.cols.mono mono)
    exact pair_zero ht hj hw hf ha hb hq hij
      (sub_eq_add_neg (r a b) _ ▸ (w hu (he h₁) (he h₂)).add (w (he h₁) (he h₂) hu).neg)
  have im : univ.image e = {e 0, e 1, e 2, e 3} := by
    rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]; simp
  have ma i := supp_subset (mem_image_of_mem e (mem_univ i)) (e i).a_mem
  have mb i := supp_subset (mem_image_of_mem e (mem_univ i)) (e i).b_mem
  have o₁ : loop.On (footprint (univ.image e)) := .mul (.mul (.mul
    (br_on (ma _) (ma _)) (br_on (mb _) (mb _))) (br_on (ma _) (ma _))) (br_on (mb _) (mb _))
  have o₂ : loop'.On (footprint (univ.image e)) := .mul (.mul (.mul
    (br_on (mb _) (mb _)) (br_on (ma _) (ma _))) (br_on (mb _) (mb _))) (br_on (ma _) (ma _))
  have sp {B : Op} (hB : B.On (footprint (univ.image e))) : read (B * (bra x x' * bra y' y)) =
      ((bra x x' * bra y' y) • P ∅) W * (B • J (univ.image e)) 0 := by
    have := ht.split_op (S := ∅) (T := univ.image e) (.empty s) (by simpa using hf.image univ)
      (A := bra x x' * bra y' y) (W := W) (U := 0)
      (by simpa using (bra_on hx.cols hx'.cols).mul (bra_on hy'.cols hy.cols)) hB
      (by simpa using hw) (HMat.on_zero _)
    rw [mul_comm B]
    simpa [read] using this
  have dj {i j : Fin 4} (hij : i ≠ j) := hf.pair hij
  have loop4 {E F G H} := hj.four (E := E) (F := F) (G := G) (H := H)
    (dj (by decide : (0 : Fin 4) ≠ 1))
    (dj (by decide : (0 : Fin 4) ≠ 2)) (dj (by decide : (0 : Fin 4) ≠ 3))
    (dj (by decide : (1 : Fin 4) ≠ 2)) (dj (by decide : (1 : Fin 4) ≠ 3))
    (dj (by decide : (2 : Fin 4) ≠ 3))
  have v₁ : (loop • J (univ.image e)) 0 = 2 := by
    simpa [im, loop, hq] using loop4 (e 0).reads_rev (e 1).reads_self (e 2).reads_rev
      (e 3).reads_self (by simp [ha]) (by simp [hb]) (by simp [ha]) (by simp [hb])
  have v₂ : (loop' • J (univ.image e)) 0 = -2 := by
    simpa [im, loop', hq] using loop4 (e 0).reads_self (e 1).reads_rev (e 2).reads_self
      (e 3).reads_rev (by simp [hb]) (by simp [ha]) (by simp [hb]) (by simp [ha])
  rw [two_mul] at k
  simp only [map_add, map_sub, sp o₁, sp o₂, v₁, v₂,
    (z (by decide : (0 : Fin 4) ≠ 1) 2 3 (by decide) (by decide)),
    (z (by decide : (0 : Fin 4) ≠ 2) 1 3 (by decide) (by decide)),
    (z (by decide : (0 : Fin 4) ≠ 3) 1 2 (by decide) (by decide)),
    (z (by decide : (1 : Fin 4) ≠ 2) 3 0 (by decide) (by decide)),
    (z (by decide : (1 : Fin 4) ≠ 3) 2 0 (by decide) (by decide)),
    (z (by decide : (2 : Fin 4) ≠ 3) 1 0 (by decide) (by decide))] at k
  change _ = read _
  linarith

/-- Take four edges labelled by the standard basis `qb` and fresh from `f`. If `f` is labelled
`qb k`, it reads the same as the signed path through the three edges other than `k`. -/
lemma edge_eq_tri (ht : Tensorial J s P) (hj : Test J) (hw : W.On s) {f : Edge}
    (hd : Disjoint s f.supp) (hf : FreshFamily (s ∪ f.supp) e)
    (ha : ∀ i, color (e i).a = c) (hb : ∀ i, color (e i).b = d) (hq : ∀ i, (e i).q = qb i)
    (fa : color f.a = c) (fb : color f.b = d) {k : Fin 4} (fq : f.q = qb k)
    (hx : x.RealRay c s) (hy : y.RealRay d s) :
    (arc x y f • P {f}) W = (tri e x y k • P (({k}ᶜ : Finset _).image e)) W := by
  have h := volume (ht.bind_single hd) hj (hw.mono subset_union_left) hf ha hb hq
    (hx.mono subset_union_left) (.unit' (mem_union_right _ f.a_mem) fa)
    (hy.mono subset_union_left) (.unit' (mem_union_right _ f.b_mem) fb)
  have peel (j) : ((arc (unitRow f.a) (unitRow f.b) (e j) * tri e x y j) •
      P ({f} ∪ univ.image e)) W =
      (tri e x y j • P (({j}ᶜ : Finset _).image e)) W * (-2 * ⟪qb j, qb k⟫) := by
    have hu : {f} ∪ univ.image e = ({j}ᶜ : Finset _).image e ∪ {f, e j} := by
      rw [← union_compl ({j} : Finset (Fin 4)), image_union, image_singleton]
      ext; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have fj := disjoint_union_left.mp (hf.disjoint j)
    have hr : Fresh (s ∪ footprint (({j}ᶜ : Finset _).image e)) {f, e j} := by
      have cf := (hf.image {j}ᶜ).disjoint
      have cj := hf.sep (disjoint_compl_left (a := ({j} : Finset (Fin 4))))
      refine (Fresh.singleton.mpr ?_).insert ?_
      · exact disjoint_union_left.mpr ⟨fj.1, by simpa using cj⟩
      · simp only [footprint_singleton, disjoint_union_left] at cf ⊢
        exact ⟨⟨hd, cf.2.symm⟩, fj.2.symm⟩
    rw [mul_comm (arc ..), hu, ← add_zero W, ht.split_op
      ((hf.mono subset_union_left).image _) hr (tri_on hx.cols hy.cols j)
      (by simpa using arc_on (QMat.cols_unitRow f.a_mem) (QMat.cols_unitRow f.b_mem) (e j))
      (hw.mono subset_union_left) (HMat.on_zero _),
      moment_two hj fj.2 f.reads_self (fa.trans (ha j).symm) (fb.trans (hb j).symm), hq, fq,
      add_zero]
  simp only [PSys.bind_apply, union_empty, sum_smul, Poly.sum_apply, peel,
    orthonormal_iff_ite.mp qb.orthonormal, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true] at h
  rw [arc, bra_comm y]
  linarith

/-- Two edges with the same label `qb k` and the same colors give equal readings. -/
lemma arc_ind (ht : Tensorial J s P) (hj : Test J) (hw : W.On s) {e f : Edge}
    (he : Disjoint s e.supp) (hf : Disjoint s f.supp) (ea : color e.a = c) (eb : color e.b = d)
    (fa : color f.a = c) (fb : color f.b = d) {k : Fin 4} (eq : e.q = qb k) (fq : f.q = qb k)
    (hx : x.RealRay c s) (hy : y.RealRay d s) :
    (arc x y e • P {e}) W = (arc x y f • P {f}) W := by
  obtain ⟨g,hg,ga,gb,gq⟩ := exists_edges (s ∪ (e.supp ∪ f.supp)) (fun _ => c) (fun _ => d)
    (q := qb) qb.orthonormal.1
  rw [edge_eq_tri ht hj hw he (hg.mono (union_subset_union Subset.rfl subset_union_left))
      ga gb gq ea eb eq hx hy,
    edge_eq_tri ht hj hw hf (hg.mono (union_subset_union Subset.rfl subset_union_right))
      ga gb gq fa fb fq hx hy]

/-- Casimir with all edges disjoint, for a frame labelled by the standard basis `qb`. -/
public lemma Frame.casimir (F : Frame s c d qb) (ht : Tensorial J s P) (hj : Test J)
    (hw : W.On s) (hx : x.RealRay c s) (hx' : x'.RealRay c s)
    (hy : y.RealRay d s) (hy' : y'.RealRay d s) :
    -2 * ((bra x x' * bra y y') • P ∅) W =
      ∑ i, ((arc x y (F.e i) * arc x' y' (F.f i)) • P {F.e i,F.f i}) W := by
  obtain ⟨g,hg,ga,gb,gq⟩ := exists_edges (s ∪ footprint (univ.image F.fam))
    (fun _ => c) (fun _ => d) (q := qb) qb.orthonormal.1
  have gs := hg.mono (subset_union_left (s₁ := s))
  rw [bra_comm y, volume ht hj hw gs ga gb gq hx hx' hy hy', sum_smul, Poly.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  let C := ({k}ᶜ : Finset (Fin 4)).image g
  have hC : Fresh s C := gs.image _
  have sub (i) : (F.fam i).supp ⊆ footprint (univ.image F.fam) :=
    supp_subset (mem_image_of_mem _ (mem_univ i))
  have fC : Disjoint (s ∪ footprint C) (F.f k).supp := disjoint_union_left.mpr
    ⟨F.df k, (disjoint_union_left.mp (hg.image _).disjoint).2.symm.mono_right (sub _)⟩
  have gC : Disjoint (s ∪ footprint C) (g k).supp := disjoint_union_left.mpr
    ⟨gs.disjoint k, by simpa using hg.sep (disjoint_compl_left (a := ({k} : Finset (Fin 4))))⟩
  have hu : univ.image g = C ∪ {g k} := by
    rw [← union_compl ({k} : Finset (Fin 4)), image_union, image_singleton, union_comm]
  -- Replace `g k` by `f k`, then the remaining path by `e k`.
  have h₁ := arc_ind ((ht.bind hC).op (tri_on (e := g) hx.cols hy.cols k)) hj
    (hw.mono subset_union_left) gC fC (ga k) (gb k) (F.fa k) (F.fb k) (gq k) (F.fq k)
    (hx'.mono subset_union_left) (hy'.mono subset_union_left)
  have h₂ := edge_eq_tri ((ht.bind_single (F.df k)).op (arc_on hx'.cols hy'.cols (F.f k))) hj
    (hw.mono subset_union_left) (disjoint_union_left.mpr ⟨F.de k, (F.cross k k).symm⟩)
    (hg.mono (union_subset (union_subset_union Subset.rfl (sub _)) ((sub _).trans
      subset_union_right))) ga gb gq (F.ea k) (F.eb k) (F.eq k)
    (hx.mono subset_union_left) (hy.mono subset_union_left)
  simp only [Pi.smul_apply, PSys.bind_apply, ← mul_smul] at h₁ h₂
  rw [hu, h₁, mul_comm (arc x' ..), union_comm, ← h₂, union_comm]
  rfl

end QProof
end OAI.NumberTheory.BSD.RADCOM.Eul
