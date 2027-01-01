/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color
public import OAI.NumberTheory.BSD.RADCOM.QuaternionMk
import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Core

@[expose] public noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Loop

open Color

class Moves (α : Type*) where
  src : α → Color
  tgt : α → Color
  rv : α → α
  rv_rv (x) : rv (rv x) = x
  src_rv (x) : src (rv x) = tgt x
  tgt_rv (x) : tgt (rv x) = src x

attribute [simp] Moves.rv_rv Moves.src_rv Moves.tgt_rv

open Moves
variable {α : Type*} [Moves α]
variable {u v : List α} {a b c : Color}

/-- Reversed traversal. -/
def rev (w : List α) : List α := w.reverse.map rv

@[simp]
theorem rev_rev (w : List α) : rev (rev w) = w := by
  simp [rev, ← List.map_reverse, Function.comp_def]
@[simp]
theorem rev_nil : rev ([] : List α) = [] := rfl
@[simp]
theorem rev_append (u v : List α) : rev (u ++ v) = rev v ++ rev u := by simp [rev]
@[simp]
theorem rev_cons (x : α) (w : List α) : rev (x :: w) = rev w ++ [rv x] := by simp [rev]

/-- `Walk b w a` if w goes from a to b (last step first). -/
def Walk (b : Color) (w : List α) (a : Color) : Prop :=
  match w with
  | [] => b = a
  | x :: u => b = tgt x ∧ Walk (src x) u a

@[simp]
theorem walk_nil : Walk b ([] : List α) a ↔ b = a := Iff.rfl
@[simp]
theorem walk_cons {x : α} : Walk b (x :: u) a ↔ b = tgt x ∧ Walk (src x) u a := Iff.rfl

theorem Walk.nil (a : Color) : Walk a ([] : List α) a := rfl
theorem Walk.one (x : α) : Walk (tgt x) [x] (src x) := by simp

theorem walk_append : Walk c (u ++ v) a ↔ ∃ b, Walk c u b ∧ Walk b v a := by
  induction u generalizing c with
  | nil => simp
  | cons x u ih => simp only [List.cons_append, walk_cons, ih, and_assoc, ← exists_and_left]

theorem Walk.append (hu : Walk c u b) (hv : Walk b v a) : Walk c (u ++ v) a :=
  walk_append.mpr ⟨_, hu, hv⟩

theorem Walk.rev (hu : Walk b u a) : Walk a (rev u) b := by
  induction u generalizing b with
  | nil => exact (show b = a from hu).symm
  | cons x u ih =>
    obtain ⟨rfl, hv⟩ := walk_cons.mp hu
    rw [rev_cons]
    exact (ih hv).append (by simp)

structure IsTrace (t : List α → ℝ) : Prop where
  nil : t [] = 2
  cyc : ∀ {a b u v}, Walk b u a → Walk a v b → t (u ++ v) = t (v ++ u)
  skein : ∀ {a u v}, Walk a u a → Walk a v a → t (u ++ v) + t (u ++ rev v) = t u * t v

/-- Anchors including the M phase step. -/
structure Token (α : Type*) [Moves α] where
  i : α
  b : α
  x : α
  src_i : src i = M
  tgt_i : tgt i = M
  src_b : src b = M
  tgt_b : tgt b = M
  src_x : src x = E
  tgt_x : tgt x = M

attribute [simp] Token.src_i Token.tgt_i Token.src_b Token.tgt_b Token.src_x Token.tgt_x

namespace Token

def τ (S : Token α) (t : List α → ℝ) : ℝ := t [rv S.b, S.i, S.b, rv S.i]

structure Live (S : Token α) (t : List α → ℝ) : Prop extends IsTrace t where
  i_re : t [S.i] = 0
  i_back : t [rv S.i, S.i] = 2
  b_back : t [rv S.b, S.b] = 2
  x_back : t [rv S.x, S.x] = 2
  lt : S.τ t < 2

def d (S : Token α) (t : List α → ℝ) : ℝ := √(2 - S.τ t)

def hop (S : Token α) : Color → List α
  | E => [S.x]
  | M => []

def conj (S : Token α) : List α := [S.i, S.b, rv S.i]

def coords (S : Token α) (t : List α → ℝ) (w : List α) : ℍ :=
  qmk (t w / 2) (- t (w ++ [S.i]) / 2) (-(t (w ++ [S.b]) - t (w ++ S.conj)) / S.d t / 2)
    (-(t (w ++ [S.i, S.b]) - t (w ++ S.i :: S.conj)) / S.d t / 2)

def route (S : Token α) (b : Color) (w : List α) (a : Color) : List α :=
  S.hop b ++ w ++ rev (S.hop a)

def val (S : Token α) (t : List α → ℝ) (x : α) : ℍ := S.coords t (S.route (tgt x) [x] (src x))

def eval (S : Token α) (t : List α → ℝ) (w : List α) : ℍ := (w.map (S.val t)).prod

variable {t : List α → ℝ} {S : Token α}

@[simp]
theorem eval_nil : S.eval t [] = 1 := rfl

@[simp]
theorem eval_cons {x : α} : S.eval t (x :: u) = S.val t x * S.eval t u := List.prod_cons

@[simp]
theorem eval_append : S.eval t (u ++ v) = S.eval t u * S.eval t v := by simp [eval]

theorem Live.d_pos (h : S.Live t) : 0 < S.d t := Real.sqrt_pos.mpr (sub_pos.mpr h.lt)

theorem wi (S : Token α) : Walk M [S.i] M := by simp
theorem wb (S : Token α) : Walk M [S.b] M := by simp
theorem wx (S : Token α) : Walk M [S.x] E := by simp
theorem wh (S : Token α) (a : Color) : Walk M (S.hop a) a := by cases a <;> simp [hop]

theorem walk_route (S : Token α) (hu : Walk b u a) : Walk M (S.route b u a) M :=
  ((S.wh b).append hu).append (S.wh a).rev

end Token

end OAI.NumberTheory.BSD.RADCOM.Loop

end

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Loop.Token

open Color Moves
open scoped Quaternion RealInnerProductSpace

private structure Word (α : Type*) [Moves α] where
  w : List α
  path : Walk M w M

variable {α : Type*} [Moves α]

private theorem Word.ext {x y : Word α} (h : x.w = y.w) : x = y := by cases x; cases y; cases h; rfl

private instance : Monoid (Word α) where
  one := ⟨[], .nil M⟩
  mul x y := ⟨x.w ++ y.w, x.path.append y.path⟩
  one_mul _ := rfl
  mul_one x := Word.ext <| List.append_nil x.w
  mul_assoc x y z := Word.ext <| List.append_assoc x.w y.w z.w

private instance : StarMul (Word α) where
  star x := ⟨rev x.w, x.path.rev⟩
  star_involutive x := Word.ext <| rev_rev x.w
  star_mul x y := Word.ext <| rev_append x.w y.w

variable {t : List α → ℝ} {S : Token α}
variable {a b c : Color} {u v : List α}
variable (h : S.Live t)
include h

private theorem coords_laws
    : Core.Laws (fun x : Word α => S.coords t x.w) ⟨_, S.wi⟩ ⟨_, S.wb⟩ (S.d t) :=
  Core.result (t := fun x : Word α => t x.w) (i := ⟨_, S.wi⟩) (b := ⟨_, S.wb⟩) (d := S.d t) {
    one := h.nil
    cyc := fun x y => h.cyc x.path y.path
    skein := fun x y => h.skein x.path y.path
    i_re := h.i_re
    i_back := h.i_back
    b_back := h.b_back
    sq := Real.sq_sqrt (sub_nonneg.mpr h.lt.le)
    ne := h.d_pos.ne'
  }

private theorem unback
    {l : List α} (hl : Walk a l a) (hr : rev l = l) (ht : t l = 2)
    (hu : Walk b u a) (hv : Walk a v b)
    : t (u ++ l ++ v) = t (u ++ v) := by
  rw [h.cyc (hu.append hl) hv, ← List.append_assoc]
  have e := h.skein (hv.append hu) hl
  rw [hr, ht, h.cyc hv hu] at e
  linarith

private theorem coords_unback
    {l : List α} (hl : Walk a l a) (hr : rev l = l) (ht : t l = 2)
    (hu : Walk M u a) (hv : Walk a v M)
    : S.coords t (u ++ l ++ v) = S.coords t (u ++ v) := by
  have e (w) (p : Walk M w M) : t (u ++ l ++ v ++ w) = t (u ++ v ++ w) := by
    rw [List.append_assoc, List.append_assoc u v]
    exact unback h hl hr ht hu (hv.append p)
  unfold coords
  rw [unback h hl hr ht hu hv, e _ S.wi, e _ S.wb, e, e, e] <;> simp [conj]

private theorem hop_back (a : Color) : t (rev (S.hop a) ++ S.hop a) = 2 := by
  cases a
  · exact h.x_back
  · exact h.nil

private theorem coords_route_append (hu : Walk c u b) (hv : Walk b v a)
    : S.coords t (S.route c (u ++ v) a)
      = S.coords t (S.route c u b) * S.coords t (S.route b v a) := by
  have e : S.coords t (S.route c u b ++ S.route b v a) = _ :=
    (coords_laws h).mul ⟨_, S.walk_route hu⟩ ⟨_, S.walk_route hv⟩
  refine Eq.trans ?_ e
  have d :=
    coords_unback h ((S.wh b).rev.append (S.wh b)) (by simp) (hop_back h b) ((S.wh c).append hu)
      (hv.append (S.wh a).rev)
  simpa only [route, List.append_assoc] using d.symm

private theorem coords_hop (a : Color) : S.coords t (S.hop a ++ rev (S.hop a)) = 1 := by
  have e : t (S.hop a ++ rev (S.hop a)) = 2 := (h.cyc (S.wh a) (S.wh a).rev).trans (hop_back h a)
  have d := coords_unback h ((S.wh a).append (S.wh a).rev) (by simp) e (.nil M) (.nil M)
  simp only [List.nil_append, List.append_nil] at d
  exact d.trans (coords_laws h).one

namespace Live

public theorem eval_eq (hu : Walk b u a) : S.eval t u = S.coords t (S.route b u a) := by
  induction u generalizing b with
  | nil =>
    rw [walk_nil] at hu
    simp [hu, route, coords_hop h]
  | cons x u ih =>
    obtain ⟨rfl, hv⟩ := walk_cons.mp hu
    rw [eval_cons, ih hv]
    exact (coords_route_append h (Walk.one x) hv).symm

public theorem eval_re (hu : Walk a u a) : (S.eval t u).re = t u / 2 := by
  have e : t (S.route a u a) = t u := by
    unfold route
    rw [List.append_assoc, h.cyc (S.wh a) (hu.append (S.wh a).rev)]
    simpa only [List.append_nil, List.append_assoc] using
      (unback h ((S.wh a).rev.append (S.wh a)) (by simp) (hop_back h a) hu (.nil _))
  rw [h.eval_eq hu]
  simp [coords, e]

public theorem val_rv (x : α) : S.val t (rv x) = star (S.val t x) := by
  have e : S.coords t (rev (S.route (tgt x) [x] (src x))) = star (S.val t x) :=
    (coords_laws h).rev ⟨_, S.walk_route (.one x)⟩
  simpa [route, val] using e

public theorem eval_rev (w : List α) : S.eval t (rev w) = star (S.eval t w) := by
  induction w with
  | nil => simp
  | cons x w ih => simp [ih, h.val_rv]

public theorem val_i : S.val t S.i = qi := by
  unfold val
  rw [S.src_i, S.tgt_i]
  exact (coords_laws h).q_i

public theorem val_x : S.val t S.x = 1 := by
  unfold val
  rw [S.src_x, S.tgt_x]
  exact coords_hop h E

public theorem eval_hop (a : Color) : S.eval t (S.hop a) = 1 := by cases a <;> simp [hop, h.val_x]

public theorem diff : S.val t S.b - S.eval t S.conj = (S.d t) • qj := by
  unfold val
  rw [S.src_b, S.tgt_b, h.eval_eq (a := M) (b := M) (by simp [conj])]
  exact (coords_laws h).q_diff

public theorem b_normed : (S.val t S.b).imJ = S.d t / 2 ∧ (S.val t S.b).imK = 0 := by
  have e := h.diff
  simp [conj, h.val_rv, h.val_i] at e
  constructor
  · have u := congrArg (fun q : ℍ => q.imJ) e
    simp at u
    linarith
  · have u := congrArg (fun q : ℍ => q.imK) e
    simp at u
    linarith

public theorem b_pos : 0 < (S.val t S.b).imJ := by rw [h.b_normed.1]; exact half_pos h.d_pos

public theorem eval_inner (hu : Walk b u a) (hv : Walk b v a)
    : ⟪S.eval t u, S.eval t v⟫ = t (rev u ++ v) / 2 := by
  rw [← h.eval_re (hu.rev.append hv), eval_append, h.eval_rev, real_inner_quat_def']

public theorem val_norm_sq (x : α) : ‖S.val t x‖ ^ 2 = t [rv x, x] / 2 := by
  simpa [real_inner_self_eq_norm_sq] using (h.eval_inner (.one x) (.one x))

public theorem val_unit (x : α) (e : t [rv x, x] = 2) : ‖S.val t x‖ = 1 := by
  have d := h.val_norm_sq x
  rw [e] at d
  nlinarith [norm_nonneg (S.val t x)]

/-! ### Four anchor values -/

/-- The J and K coordinates of q determine the coefficients of β and iβ
because β has positive J coordinate and zero K coordinate. -/
public theorem decompose (q : ℍ) :
    ∃ r s u v : ℝ, r • (1 : ℍ) + (s • S.val t S.b +
      (u • qi + v • (qi * S.val t S.b))) = q := by
  let β := S.val t S.b
  let s := q.imJ / β.imJ
  let v := q.imK / β.imJ
  refine ⟨q.re - s * β.re + v * β.imI, s, q.imI - s * β.imI - v * β.re, v, ?_⟩
  ext
  · simp [β]
    ring
  · simp [β]
  · simp [h.b_normed.2, s, β, h.b_pos.ne']
  · simp [h.b_normed.2, v, β, h.b_pos.ne']

omit h in
private theorem hop_length (S : Token α) (a : Color) : (S.hop a).length ≤ 1 := by
  cases a
  · exact le_rfl
  · exact Nat.zero_le _

/-- Each basis vector can be tested between any two colors. The two
endpoint hops cost at most one move each and have value one. -/
public theorem span_short (b a : Color) (P : ℍ → Prop)
    (path : ∀ w, Walk b w a → w.length ≤ 4 →
      (∀ z ∈ w, z ∈ [S.i, S.b, S.x, rv S.x]) → P (S.eval t w))
    (add : ∀ {x y}, P x → P y → P (x + y))
    (smul : ∀ (c : ℝ) {x}, P x → P (c • x)) (q : ℍ) : P q := by
  have test (w) (hw : Walk M w M) (len : w.length ≤ 2)
      (letters : ∀ z ∈ w, z ∈ [S.i, S.b]) : P (S.eval t w) := by
    have walk := ((S.wh b).rev.append hw).append (S.wh a)
    have bound : (rev (S.hop b) ++ w ++ S.hop a).length ≤ 4 := by
      simp only [List.length_append, rev, List.length_map, List.length_reverse]
      exact Nat.add_le_add (Nat.add_le_add (hop_length S b) len) (hop_length S a)
    have step := path _ walk bound
    rw [eval_append, eval_append, h.eval_rev, h.eval_hop, h.eval_hop, star_one, one_mul,
      mul_one] at step
    apply step
    intro z hz
    rcases List.mem_append.mp hz with left | right
    · rcases List.mem_append.mp left with left | middle
      · cases b <;> simp [hop] at left
        simp [left]
      · exact List.mem_append_left [S.x, rv S.x] (letters z middle)
    · cases a <;> simp [hop] at right
      simp [right]
  have one : P 1 := test [] (.nil M) (by simp) (by simp)
  have i : P qi := by
    simpa [h.val_i] using test _ S.wi (by simp) (by simp)
  have beta : P (S.val t S.b) := by
    simpa using test _ S.wb (by simp) (by simp)
  have phase : P (qi * S.val t S.b) := by
    simpa [h.val_i] using test _ (S.wi.append S.wb) (by simp) (by simp)
  obtain ⟨r, s, u, v, rfl⟩ := h.decompose q
  exact add (smul r one) (add (smul s beta) (add (smul u i) (smul v phase)))

/-- It suffices to test a proposed move value on anchor returns of length at most four. -/
public theorem val_eq_short (x : α) (q : ℍ)
    (ht : ∀ w, Walk (src x) w (tgt x) → w.length ≤ 4 →
      (∀ z ∈ w, z ∈ [S.i, S.b, S.x, rv S.x]) → t (x :: w) / 2 = (q * S.eval t w).re) :
    S.val t x = q := by
  apply star_injective
  apply ext_inner_right ℝ
  refine h.span_short (src x) (tgt x) _ ?_ ?_ ?_
  · intro w hw len letters
    have closed : Walk (tgt x) (x :: w) (tgt x) := walk_cons.mpr ⟨rfl, hw⟩
    rw [real_inner_quat_def', real_inner_quat_def', star_star, star_star, ← eval_cons,
      h.eval_re closed, ht w hw len letters]
  · intro u v hu hv
    rw [inner_add_right, inner_add_right, hu, hv]
  · intro c u hu
    rw [real_inner_smul_right, real_inner_smul_right, hu]

/-- Real multiplication against the four basis vectors separates quaternions. -/
public theorem re_mul_ext_basis {x y : ℍ} (one : x.re = y.re)
    (i : (x * qi).re = (y * qi).re)
    (beta : (x * S.val t S.b).re = (y * S.val t S.b).re)
    (phase : (x * (qi * S.val t S.b)).re = (y * (qi * S.val t S.b)).re) :
    x = y := by
  apply star_injective
  apply ext_inner_right ℝ
  intro q
  obtain ⟨r, s, u, v, rfl⟩ := h.decompose q
  simp only [inner_add_right, real_inner_smul_right]
  simp only [real_inner_quat_def', star_star, mul_one, one, i, beta, phase]

/-! ### Short closed walks -/

variable {t' : List α → ℝ}

omit h in
private theorem tau_eq_of_short (S : Token α)
    (agree : ∀ a w, Walk a w a → w.length ≤ 4 → t w = t' w) : S.τ t = S.τ t' :=
  agree M [rv S.b, S.i, S.b, rv S.i] (by simp) (by simp)

/-- The liveness conditions only use closed walks of length at most four. -/
public theorem live_of_short (tr : IsTrace t')
    (agree : ∀ a w, Walk a w a → w.length ≤ 4 → t w = t' w) : S.Live t' := by
  have back (x : α) : t [rv x, x] = t' [rv x, x] :=
    agree (src x) [rv x, x] (by simp) (by simp)
  exact {
    toIsTrace := tr
    i_re := (agree M _ S.wi (by simp)).symm.trans h.i_re
    i_back := (back S.i).symm.trans h.i_back
    b_back := (back S.b).symm.trans h.b_back
    x_back := (back S.x).symm.trans h.x_back
    lt := (tau_eq_of_short S agree) ▸ h.lt
  }

/-- The traces of b and ib fix the first two coordinates. The commutator
trace fixes the positive J coordinate, and normalization fixes K. -/
public theorem val_b_eq_of_short (k : S.Live t')
    (agree : ∀ a w, Walk a w a → w.length ≤ 4 → t w = t' w) :
    S.val t S.b = S.val t' S.b := by
  have re := h.eval_re S.wb
  rw [agree M _ S.wb (by simp), ← k.eval_re S.wb] at re
  have im := h.eval_re (S.wi.append S.wb)
  rw [agree M _ (S.wi.append S.wb) (by simp), ← k.eval_re (S.wi.append S.wb)] at im
  ext
  · simpa using re
  · simpa [h.val_i, k.val_i] using im
  · rw [h.b_normed.1, k.b_normed.1, d, d, tau_eq_of_short S agree]
  · rw [h.b_normed.2, k.b_normed.2]

/-- Three Gram entries transfer an equality of two short path values. -/
public theorem eval_eq_of_short (k : S.Live t')
    (agree : ∀ a w, Walk a w a → w.length ≤ 4 → t w = t' w)
    (hu : Walk b u a) (hv : Walk b v a) (lu : u.length ≤ 2) (lv : v.length ≤ 2)
    (eq : S.eval t u = S.eval t v) : S.eval t' u = S.eval t' v := by
  have gram {p q : List α} (wp : Walk b p a) (wq : Walk b q a)
      (lp : p.length ≤ 2) (lq : q.length ≤ 2) :
      ⟪S.eval t' p, S.eval t' q⟫ = ⟪S.eval t p, S.eval t q⟫ := by
    rw [k.eval_inner wp wq, h.eval_inner wp wq, agree _ _ (wp.rev.append wq)]
    simp only [rev, List.length_append, List.length_map, List.length_reverse]
    exact Nat.add_le_add lp lq
  rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ, real_inner_sub_sub_self,
    gram hu hu lu lu, gram hu hv lu lv, gram hv hv lv lv, ← real_inner_sub_sub_self,
    eq, sub_self, inner_zero_left]

/-- A routed move costs at most three steps. Test its real products with
1, i, β and a chosen word for iβ, then multiply the recovered move values. -/
public theorem trace_iff_short (k : S.Live t') {p : List α} (wp : Walk M p M)
    (hp : S.eval t p = qi * S.val t S.b) (kp : S.eval t' p = qi * S.val t' S.b)
    {n : ℕ} (hn : 4 ≤ n) (len : 3 + p.length ≤ n) :
    (∀ a w, Walk a w a → t w = t' w) ↔
      ∀ a w, Walk a w a → w.length ≤ n → t w = t' w := by
  refine ⟨fun all a w hw _ => all a w hw, ?_⟩
  intro agree
  have beta := h.val_b_eq_of_short k (fun a w hw l => agree a w hw (l.trans hn))
  have values (x : α) : S.val t x = S.val t' x := by
    have routeLen : (S.route (tgt x) [x] (src x)).length ≤ 3 := by
      simp only [route, List.length_append, rev, List.length_map, List.length_reverse]
      exact Nat.add_le_add (Nat.add_le_add_right (hop_length S (tgt x)) 1)
        (hop_length S (src x))
    have test {w : List α} (hw : Walk M w M) (lw : 3 + w.length ≤ n) :
        (S.val t x * S.eval t w).re = (S.val t' x * S.eval t' w).re := by
      have closed := (S.walk_route (.one x)).append hw
      have bound := Nat.add_le_add_right routeLen w.length
      have same := agree _ _ closed (by
        rw [List.length_append]
        exact bound.trans lw)
      have same_div := h.eval_re closed
      rw [same, ← k.eval_re closed] at same_div
      simpa only [route, eval_append, h.eval_rev, k.eval_rev, h.eval_hop, k.eval_hop,
        star_one, one_mul, eval_cons, eval_nil, mul_one] using same_div
    apply h.re_mul_ext_basis
    · simpa using test (.nil M) (Nat.le_of_succ_le hn)
    · simpa [h.val_i, k.val_i] using test S.wi (by simpa using hn)
    · simpa [beta] using test S.wb (by simpa using hn)
    · simpa [hp, kp, beta] using test wp len
  intro a w hw
  have same : S.eval t w = S.eval t' w := by
    rw [eval, eval, funext values]
  apply (div_left_inj' (two_ne_zero' ℝ)).mp
  rw [← h.eval_re hw, ← k.eval_re hw, same]

/-- The two moves i and b always realize the fourth basis vector. -/
public theorem trace_iff_five (tr : IsTrace t') :
    (∀ a w, Walk a w a → t w = t' w) ↔
      ∀ a w, Walk a w a → w.length ≤ 5 → t w = t' w := by
  refine ⟨fun all a w hw _ => all a w hw, ?_⟩
  intro agree
  have k := h.live_of_short tr (fun a w hw l => agree a w hw (Nat.le_succ_of_le l))
  refine (h.trace_iff_short k (S.wi.append S.wb) ?_ ?_ (by decide : 4 ≤ 5) ?_).mpr agree
  · simp [h.val_i]
  · simp [k.val_i]
  · simp

/-- A single move for iβ saves one step. Agreement through length four
transfers its value to the other trace, along with liveness. -/
public theorem trace_iff_four (tr : IsTrace t') {z : α} (wz : Walk M [z] M)
    (hz : S.val t z = qi * S.val t S.b) :
    (∀ a w, Walk a w a → t w = t' w) ↔
      ∀ a w, Walk a w a → w.length ≤ 4 → t w = t' w := by
  refine ⟨fun all a w hw _ => all a w hw, ?_⟩
  intro agree
  have k := h.live_of_short tr agree
  have phase : S.eval t [z] = S.eval t ([S.i] ++ [S.b]) := by
    simp [hz, h.val_i]
  have transfer := h.eval_eq_of_short k agree wz (S.wi.append S.wb) (by simp) (by simp) phase
  have kp : S.eval t' [z] = qi * S.val t' S.b := by
    simpa [k.val_i] using transfer
  exact (h.trace_iff_short k wz (by simp [hz]) kp le_rfl (by simp)).mpr agree

end Live
end OAI.NumberTheory.BSD.RADCOM.Loop.Token

end
