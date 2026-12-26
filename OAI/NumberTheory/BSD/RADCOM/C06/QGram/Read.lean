/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Frame
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Tools

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul.QProof

open scoped Quaternion RealInnerProductSpace
open Finset
open QMat (unitRow)

local notation "Op" => DiffOp (HMat ℕ)

/-- Path through tests: can close into a cycle with expected trace. -/
private structure Path (J : PSys) (s : Finset ℕ) (T : Finset Edge) (a b : ℕ) (A : Op) (q : ℍ)
    : Prop where
  fresh : Fresh s T
  tail : a ∈ footprint T
  head : b ∈ footprint T
  op : A.On (footprint T)
  cycle (g : Edge)
    : Disjoint (footprint T) g.supp → color a = color g.a → color b = color g.b
      → ((arc (unitRow a) (unitRow b) g * A) • J (T ∪ {g})) 0 = -2 * ⟪g.q, q⟫

variable {J P : PSys} {s : Finset ℕ} {W : HMat ℕ} {T : Finset Edge}
variable {a b : ℕ} {A : Op} {q : ℍ} {x y : QRow ℕ} {e f : Edge}

private lemma path_single (hj : Test J) (he : Disjoint s e.supp) (hr : e.Reads f) :
    Path J s {e} f.a f.b 1 f.q where
  fresh := Fresh.singleton.mpr he
  tail := by rw [footprint_singleton, ← hr.supp]; exact f.a_mem
  head := by rw [footprint_singleton, ← hr.supp]; exact f.b_mem
  op := .one
  cycle g hd ha hb := by simpa using moment_two hj (by simpa using hd) hr ha hb

private lemma path_pair (hj : Test J)
    (he : Disjoint s e.supp) (hf : Disjoint s f.supp) (hd : Disjoint e.supp f.supp)
    (hc : color e.b = color f.a) :
    Path J s {e,f} e.a f.b (br e.b f.a) (f.q * e.q) where
  fresh := (Fresh.singleton.mpr hf).insert (by simpa [he] using hd.symm)
  tail := by simp
  head := by simp
  op := br_on (by simp) (by simp)
  cycle g hg ha hb := by
    simp only [footprint_insert, footprint_singleton, disjoint_union_left] at hg
    rw [real_inner_quat_def', ← Edge.rev_q, ← mul_assoc,
      ← hj.three hd hg.1 hg.2 e.reads_self f.reads_self g.reads_rev hc hb ha.symm,
      Edge.rev_a, Edge.rev_b, br_comm g.a, mul_comm (arc ..),
      insert_union, singleton_union, mul_assoc (br e.b _), mul_comm (br f.b _)]
    rfl

variable (ht : Tensorial J s P) (hj : Test J) (hw : W.On s)
include ht hj hw

private lemma Path.expand (h : Path J s T a b A q)
    (hx : x.RealRay (color a) s) (hy : y.RealRay (color b) s)
    (F : Frame (s ∪ footprint T) (color a) (color b) qb) :
    ((bra x (unitRow a) * bra y (unitRow b) * A) • P T) W =
      ∑ i, (arc x y (F.e i) • P {F.e i}) W * ⟪qb i, q⟫ := by
  apply mul_left_cancel₀ (show (-2:ℝ) ≠ 0 by norm_num)
  rw [mul_smul, show A • P T = (A • P.bind T) ∅ by simp,
    F.casimir ((ht.bind h.fresh).op (h.op.mono subset_union_right)) hj
      (hw.mono subset_union_left)
      (hx.mono subset_union_left) (.unit (mem_union_right _ h.tail))
      (hy.mono subset_union_left) (.unit (mem_union_right _ h.head)), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨he,het⟩ := disjoint_union_left.mp (F.de i)
  obtain ⟨hf,hft⟩ := disjoint_union_left.mp (F.df i)
  have fr : Fresh (s ∪ footprint {F.e i}) (T ∪ {F.f i}) := by
    refine (Fresh.old_union.mpr ⟨h.fresh,h.fresh.batch, by simpa using het.symm⟩).append ?_
    rw [Fresh.singleton, footprint_singleton, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hf,F.cross i i⟩,hft⟩
  have ao := (arc_on (QMat.cols_unitRow h.tail) (QMat.cols_unitRow h.head) (F.f i)).mul
    (h.op.mono subset_union_left)
  rw [Pi.smul_apply, PSys.bind_apply, ← singleton_union, union_left_comm,
    ← mul_smul, mul_assoc, mul_left_comm (-2:ℝ),
    ← F.fq, ← h.cycle (F.f i) hft (F.fa i).symm (F.fb i).symm,
    ← ht.split_op (Fresh.singleton.mpr he) fr
      (by rw [footprint_singleton]; exact arc_on hx.cols hy.cols _)
      (by rw [footprint_union, footprint_singleton]; exact ao)
      (hw.mono subset_union_left) (HMat.on_zero _), add_zero]

private lemma arc_expand (he : Disjoint s e.supp)
    {c d : Color} (ha : color e.a = c) (hb : color e.b = d)
    (hx : x.RealRay c s) (hy : y.RealRay d s)
    {t} (F : Frame t c d qb) (hst : s ∪ e.supp ⊆ t) :
    (arc x y e • P {e}) W =
      ∑ i, (arc x y (F.e i) • P {F.e i}) W * ⟪qb i,e.q⟫ := by
  subst c d
  simpa only [mul_one] using!
    (path_single hj he e.reads_self).expand ht hj hw hx hy (F.mono (by simpa))

open GramAux
variable {i j : ℕ}

omit ht hj hw in
private lemma re_sum (r : Fin 4 → ℝ) :
    -2 * (q * ((-(1/2 : ℝ)) • ∑ k, r k • star (qb k))).re =
      ∑ k, r k * ⟪qb k,q⟫ := by
  conv_lhs => arg 2; arg 1; arg 1; rw [← star_star q]
  rw [← real_inner_quat_def', real_inner_smul_right, ← mul_assoc,
    show (-2:ℝ) * -(1/2) = 1 by norm_num, one_mul, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, real_inner_quat_def', star_star,
    real_inner_comm, Quaternion.inner_def]

private lemma Path.raw_read (h : Path J s T a b A q)
    (hi : i ∈ s) (hj' : j ∈ s) (ha : color i = color a) (hb : color j = color b) :
    ((br i a * br j b * A) • P T) W = -2 * (q * raw s P W i j).re := by
  -- Use one frame for the path and all four probes defining the raw entry.
  let E := edge s (color i) (color j)
  let t := footprint (univ.image E)
  obtain ⟨F⟩ := exists_frame ((s ∪ footprint T) ∪ t) (color a) (color b) qb.orthonormal
  have hx := QMat.RealRay.unit' hi ha
  have hy := QMat.RealRay.unit' hj' hb
  unfold br
  rw [h.expand ht hj hw hx hy (F.mono subset_union_left), raw_apply P W hi hj', re_sum]
  refine sum_congr rfl fun k _ => ?_
  -- The probe labelled qb k picks out just the kth frame coefficient.
  obtain ⟨he, hea, heb, heq⟩ := edge_spec s (color i) (color j) k
  have hs : (E k).supp ⊆ t := supp_subset (mem_image_of_mem E (mem_univ k))
  have hk := arc_expand ht hj hw he (hea.trans ha) (heb.trans hb) hx hy F
    (union_subset_union subset_union_left hs)
  rw [heq] at hk
  simp only [orthonormal_iff_ite.mp qb.orthonormal, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq'] at hk
  exact congrArg (· * ⟪qb k, q⟫) hk.symm

private lemma raw_eq (hi : i ∈ s) (hj' : j ∈ s) :
    raw s P W i j = gram s P W i j := by
  have hh : raw s P W i j = star (raw s P W j i) := by
    apply edge_probe s (color i) (color j)
    intro e he ha hb
    have h := (path_single hj he e.reads_rev).raw_read ht hj hw hj' hi hb ha
    rw [Edge.rev_a, Edge.rev_b, Edge.rev_q, ← real_inner_quat_def'] at h
    rw [← (path_single hj he e.reads_self).raw_read ht hj hw hi hj' ha hb,
      mul_comm (br i _), h, Quaternion.inner_def]
  rw [gram, HMat.mat_herm, QMat.smul_apply, QMat.add_apply, QMat.adj_apply, ← hh,
    ← two_smul ℝ, smul_smul]
  norm_num

private lemma Path.read (h : Path J s T a b A q)
    (hx : x.RealRay (color a) s) (hy : y.RealRay (color b) s) :
    ((bra x (unitRow a) * bra y (unitRow b) * A) • P T) W =
      -2 * (q * (gram s P W).rowPair x y).re := by
  rw [show q = star (star q) by simp, ← real_inner_quat_def']
  refine hx.inductionOn ?_ (fun i hi ha => ?_) (fun _ _ _ _ h₁ h₂ => ?_)
    (fun r _ _ ih => ?_)
  · simp
  · refine hy.inductionOn ?_ (fun j hj' hb => ?_) (fun _ _ _ _ h₁ h₂ => ?_)
      (fun r _ _ ih => ?_)
    · simp
    · rw [HMat.rowPair_unitRow, real_inner_quat_def', star_star, ← raw_eq ht hj hw hi hj']
      exact h.raw_read ht hj hw hi hj' ha hb
    · rw [bra_add_left, mul_add, add_mul, add_smul, Poly.add_apply, h₁, h₂,
        HMat.rowPair_add_right, inner_add_right, mul_add]
    · rw [bra_smul_left, mul_smul_comm, smul_mul_assoc, smul_assoc, Poly.smul_apply, ih,
        HMat.rowPair_smul_right, real_inner_smul_right, mul_left_comm r]
  · rw [bra_add_left, add_mul, add_mul, add_smul, Poly.add_apply, h₁, h₂,
      HMat.rowPair_add_left, inner_add_right, mul_add]
  · rw [bra_smul_left, smul_mul_assoc, smul_mul_assoc, smul_assoc, Poly.smul_apply, ih,
      HMat.rowPair_smul_left, real_inner_smul_right, mul_left_comm r]

public lemma single (he : Disjoint s e.supp)
    (hx : x.RealRay (color e.a) s) (hy : y.RealRay (color e.b) s) :
    (arc x y e • P {e}) W = -2 * (e.q * (gram s P W).rowPair x y).re := by
  simpa only [arc,mul_one] using (path_single hj he e.reads_self).read ht hj hw hx hy

public lemma pair (he : Disjoint s e.supp) (hf : Disjoint s f.supp)
    (hd : Disjoint e.supp f.supp) (hc : color e.b = color f.a)
    (hx : x.RealRay (color e.a) s) (hy : y.RealRay (color f.b) s) :
    ((bra x (unitRow e.a) * br e.b f.a * bra y (unitRow f.b)) • P {e,f}) W =
      -2 * (f.q * e.q * (gram s P W).rowPair x y).re := by
  rw [mul_right_comm]
  exact (path_pair hj he hf hd hc).read ht hj hw hx hy

public lemma square {c} (hx : x.RealRay c s) :
    (ux x • P ∅) W = (gram s P W).quad x.adj := by
  -- The label 1 reads the real part. Contract at x to separate the one-edge moment.
  obtain ⟨e, he, ha, hb, hq⟩ := exists_edge s c c (q := 1) (by simp)
  have read := single ht hj hw he (x := x) (y := x) (by rwa [ha]) (by rwa [hb])
  have ta := (QMat.RealRay.unit' e.a_mem ha).tint
  have tb := (QMat.RealRay.unit' e.b_mem hb).tint
  rw [arc, bra_comm x (unitRow e.a), (ht.shell_single he).contract ta hx.tint tb,
    ← br, br_comm, hq, one_mul, HMat.rowPair_self_re] at read
  have split := ht.split_single_op he (ux_on hx.cols) (br_on e.b_mem e.a_mem)
    hw (HMat.on_zero _)
  rw [add_zero, hj.one e.reads_self (hb.trans ha.symm), hq, Quaternion.re_one, mul_one] at split
  rw [split, mul_comm] at read
  exact mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0) read

end OAI.NumberTheory.BSD.RADCOM.Eul.QProof
