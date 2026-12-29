/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.Probe

structure Pair (T : Tower) (d : HMat ℕ) where
  s : T.A
  t : T.A
  pen : T.Pencil d s t

namespace Pair
variable {T : Tower} {d : HMat ℕ} (p : Pair T d)

/-- Column entries. -/
def c : Bool → T.A
  | false => p.s
  | true => p.t

/-- Row entries. -/
def r : Bool → T.A
  | false => -p.t
  | true => p.s

theorem c_mem : ∀ i, p.c i ∈ T.H d
  | false => p.pen.left
  | true => p.pen.right

theorem r_mem : ∀ i, p.r i ∈ T.H d
  | false => (T.H d).neg_mem p.pen.right
  | true => p.pen.left

end Pair

def axes (x y : ℕ) : Finset ℕ := {x} ∪ {y}

/-- Width constraints. -/
structure Steps (x y : ℕ) where
  w : HMat ℕ
  a : HMat ℕ
  b : HMat ℕ
  u : HMat ℕ
  v : HMat ℕ
  d : HMat ℕ
  e : HMat ℕ
  ne : x ≠ y
  a_width : a.Width {x}
  b_width : b.Width {y}
  u_width : u.Width {x}
  v_width : v.Width {y}
  d_width : d.Width (axes x y)
  e_width : e.Width (axes x y)
  d_step : d.Step
  e_step : e.Step
  ver_step : (u - a).Step
  hor_step : (v - b).Step
  start : w + d = a + b
  stop : w + d + d + e = u + v

/-- Probe plan. -/
structure Plan (T : Tower) (x y : ℕ) extends Steps x y where
  r : Pair T d
  c : Pair T e
  I : Type
  [fin : Fintype I]
  ver : Bool → I → T.A
  hor : Bool → I → T.A
  ver_mem (i k) : ver i k ∈ T.H (u - a)
  hor_mem (j k) : hor j k ∈ T.H (v - b)
  factor (i j) : c.c j * r.r i = ∑ k, ver i k * hor j k
  pad_ver : ∃ p : Pair T (u - a), ∀ (b l : Bool), ∃ k, ∀ i, ver i k = if i = b then p.c l else 0
  pad_hor : ∃ p : Pair T (v - b), ∀ (b l : Bool), ∃ k, ∀ j, hor j k = if j = b then p.r l else 0

attribute [instance] Plan.fin

variable {T : Tower} {x y : ℕ}

namespace Steps
variable (s : Steps x y)

theorem w_width : s.w.Width (axes x y) := by
  rw [show s.w = s.a + s.b - s.d by rw [← s.start]; abel]
  exact
    ((s.a_width.mono Finset.subset_union_left).add (s.b_width.mono Finset.subset_union_right)).sub
      s.d_width

theorem ver_width : (s.u - s.a).Width {x} := s.u_width.sub s.a_width

theorem hor_width : (s.v - s.b).Width {y} := s.v_width.sub s.b_width

theorem diff : s.e + s.d = (s.u - s.a) + (s.v - s.b) := by
  rw [show (s.u - s.a) + (s.v - s.b) = s.u + s.v - (s.a + s.b) by abel, ← s.start, ← s.stop]
  abel

/-! Factor a matrix of sections. -/

private theorem factor
    [T.Laws] (M : Bool → Bool → T.A) (hm : ∀ i j, M i j ∈ T.H ((s.u - s.a) + (s.v - s.b)))
    : ∃ (I : Type) (_ : Fintype I) (g h : Bool → I → T.A),
      (∀ i k, g i k ∈ T.H (s.u - s.a)) ∧ (∀ j k, h j k ∈ T.H (s.v - s.b))
        ∧ (∀ i j, M i j = ∑ k, g i k * h j k) := by
  -- Decompose each entry in the Künneth tensor product, then take the
  -- disjoint union of the terms, extending each factor by zero.
  have terms (i j) : ∃ (r : ℕ) (g : Fin r → T.H (s.u - s.a)) (h : Fin r → T.H (s.v - s.b)),
      M i j = ∑ k, (g k : T.A) * (h k : T.A) := by
    have mem := hm i j
    rw [← T.tensorMul_range s.ver_width s.hor_width (by simp [s.ne])] at mem
    obtain ⟨z, hz⟩ := mem
    obtain ⟨r, g, h, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    exact ⟨r, g, h, by simpa using hz.symm⟩
  choose r g h eq using terms
  refine ⟨Σ i, Σ j, Fin (r i j), inferInstance,
    fun i k => if i = k.1 then (g k.1 k.2.1 k.2.2 : T.A) else 0,
    fun j k => if j = k.2.1 then (h k.1 k.2.1 k.2.2 : T.A) else 0, ?_, ?_, ?_⟩
  · intro i k; dsimp only; split; exact (g ..).property; exact zero_mem _
  · intro j k; dsimp only; split; exact (h ..).property; exact zero_mem _
  · intro i j
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · simpa using eq i j
      · intro l _ hl; simp [Ne.symm hl]
    · intro l _ hl; simp [Ne.symm hl]

variable (T)

private theorem cog [T.Laws] {w : HMat ℕ} (hw : w.Step) : Nonempty (Pair T w) :=
  let ⟨a, b, h⟩ := T.exists_pencil hw
  ⟨⟨a, b, h⟩⟩

theorem exists_plan [T.Laws] : ∃ p : Plan T x y, p.toSteps = s := by
  obtain ⟨r⟩ := cog T s.d_step
  obtain ⟨c⟩ := cog T s.e_step
  obtain ⟨m⟩ := cog T s.ver_step
  obtain ⟨n⟩ := cog T s.hor_step
  obtain ⟨I, _, g, h, hg, hh, e⟩ :=
    s.factor
      (fun i j => c.c j * r.r i)
      (fun i j => by rw [← s.diff]; exact T.mul_mem (c.c_mem j) (r.r_mem i))
  let J := Bool × Bool
  refine ⟨
    {
      toSteps := s
      r := r
      c := c
      I := I ⊕ J ⊕ J
      ver i := Sum.elim (g i) (Sum.elim (fun k => if i = k.1 then m.c k.2 else 0) (fun _ => 0))
      hor j := Sum.elim (h j) (Sum.elim (fun _ => 0) (fun k => if j = k.1 then n.r k.2 else 0))
      ver_mem := ?_
      hor_mem := ?_
      factor := ?_
      pad_ver := ⟨m, fun b l => ⟨.inr (.inl (b, l)), fun _ => rfl⟩⟩
      pad_hor := ⟨n, fun b l => ⟨.inr (.inr (b, l)), fun _ => rfl⟩⟩
    },
    rfl
  ⟩
  · rintro i (_ | _ | _)
    · exact hg ..
    · simp only [Sum.elim_inr, Sum.elim_inl]; split; exact m.c_mem _; exact zero_mem _
    · exact zero_mem _
  · rintro i (_ | _ | _)
    · exact hh ..
    · exact zero_mem _
    · simp only [Sum.elim_inr]; split; exact n.r_mem _; exact zero_mem _
  · intro i j; simp [Fintype.sum_sum_type, e]

end Steps

def test (x y : ℕ) : HMat ℕ := (QMat.unitRow x + QMat.unitRow y).sq

/-- We can probe both the positive and negative test width. -/
theorem plans (T : Tower) [T.Laws] (ne : x ≠ y) (col : color x = color y)
    : (∃ p : Plan T x y, p.w = test x y) ∧ (∃ p : Plan T x y, p.w = - test x y) := by
  let X := QMat.unitRow x
  let Y := QMat.unitRow y
  let d := (X + Y).sq
  let e := (X - Y).sq
  let A := HMat.diagId {x} + HMat.diagId {x}
  let B := HMat.diagId {y} + HMat.diagId {y}
  have xray : X.Ray (color x) := QMat.Graded.unitRow x
  have yray : Y.Ray (color x) := by rw [col]; exact QMat.Graded.unitRow y
  have xc : X.Cols (axes x y) := QMat.cols_unitRow (by simp [axes])
  have yc : Y.Cols (axes x y) := QMat.cols_unitRow (by simp [axes])
  have dw := (xray.add yray).width (xc.add yc)
  have ew := (xray.sub yray).width (xc.sub yc)
  have ds := (xray.add yray).step
  have es := (xray.sub yray).step
  have aw : A.Width {x} := (HMat.Width.diagId _).add (HMat.Width.diagId _)
  have bw : B.Width {y} := (HMat.Width.diagId _).add (HMat.Width.diagId _)
  have ast : A.Step := by simpa only [two_smul] using (HMat.Step.axis x).nsmul 2
  have bst : B.Step := by simpa only [two_smul] using (HMat.Step.axis y).nsmul 2
  have eq : d + e = A + B := by
    unfold d e X Y A B
    rw [QMat.sq_add, QMat.sq_sub, QMat.sq_unitRow, QMat.sq_unitRow]
    abel
  -- Both signs use the same increments A and B. Swapping d and e
  -- changes the required starting widths from (A, B) to (0, 0).
  have make (w a b d e : HMat ℕ)
      (ha : a.Width {x}) (hb : b.Width {y})
      (hd : d.Width (axes x y)) (he : e.Width (axes x y))
      (ds : d.Step) (es : e.Step) (start : w + d = a + b) (split : d + e = A + B) :
      ∃ p : Plan T x y, p.w = w := by
    let s : Steps x y := {
      w := w
      a := a
      b := b
      u := a + A
      v := b + B
      d := d
      e := e
      ne := ne
      a_width := ha
      b_width := hb
      u_width := ha.add aw
      v_width := hb.add bw
      d_width := hd
      e_width := he
      d_step := ds
      e_step := es
      ver_step := by simpa using ast
      hor_step := by simpa using bst
      start := start
      stop := by rw [start, add_assoc (a + b), split, add_add_add_comm]
    }
    obtain ⟨p, h⟩ := s.exists_plan T
    exact ⟨p, congrArg Steps.w h⟩
  exact ⟨make d A B e d aw bw ew dw es ds eq ((add_comm ..).trans eq),
    make (-d) 0 0 d e .zero .zero dw ew ds es (by simp) eq⟩

end OAI.NumberTheory.BSD.RADCOM.Renew.Probe
