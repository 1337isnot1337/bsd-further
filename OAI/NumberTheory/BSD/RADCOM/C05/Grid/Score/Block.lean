/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Numeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Block arithmetic for the four-curve score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

variable {S : Subfield ℝ}

namespace Block

variable (U V : Block)

@[simp]
theorem of_a (a b x) : (ofEntries a b x).a = a := sub_add_cancel ..
@[simp]
theorem of_b (a b x) : (ofEntries a b x).b = b := sub_add_cancel ..
@[simp]
theorem of_x (a b x) : (ofEntries a b x).x = x := rfl

theorem coord₀ : U 0 = U.a - U.x := (add_sub_cancel_right ..).symm
theorem coord₁ : U 1 = U.b - U.x := (add_sub_cancel_right ..).symm
theorem coord₂ : U 2 = U.x := rfl

theorem eta : ofEntries U.a U.b U.x = U := by
  funext i
  fin_cases i
  · exact U.coord₀.symm
  · exact U.coord₁.symm
  · rfl

theorem ext {U V : Block} (a : U.a = V.a) (b : U.b = V.b) (x : U.x = V.x) : U = V := by
  rw [← U.eta, a, b, x, V.eta]

@[simp]
theorem add_a : (U + V).a = U.a + V.a := add_add_add_comm ..
@[simp]
theorem add_b : (U + V).b = U.b + V.b := add_add_add_comm ..
@[simp]
theorem add_x : (U + V).x = U.x + V.x := rfl

@[simp]
theorem smul_a (t : ℝ) : (t • U).a = t * U.a := (mul_add ..).symm
@[simp]
theorem smul_b (t : ℝ) : (t • U).b = t * U.b := (mul_add ..).symm
@[simp]
theorem smul_x (t : ℝ) : (t • U).x = t * U.x := rfl

theorem det_smul (t : ℝ) : (t • U).det = t ^ 2 * U.det := by
  simp only [det, smul_a, smul_b, smul_x]
  ring

variable {U V} {m n : ℝ}

theorem In.x (h : U.In S) : U.x ∈ S := h _

theorem In.add (h : U.In S) (k : V.In S) : (U + V).In S := fun i => S.add_mem (h i) (k i)

theorem In.smul (h : U.In S) {t : ℝ} (ht : t ∈ S) : (t • U).In S := fun i => S.mul_mem ht (h i)

theorem Small.mono (h : U.Small n) (le : m ≤ n) : U.Small m := ⟨
  h.toPSD,
  (by linarith [h.left, mul_le_mul_of_nonneg_right le (abs_nonneg U.x)]),
  (by linarith [h.right, mul_le_mul_of_nonneg_right le (abs_nonneg U.x)])
⟩

theorem Small.le_a (h : U.Small 1) : U.a ≤ 1 := by linarith [h.left, abs_nonneg U.x]
theorem Small.le_b (h : U.Small 1) : U.b ≤ 1 := by linarith [h.right, abs_nonneg U.x]

theorem Small.le_det (h : U.Small 1) : U.det ≤ 1 :=
  (sub_le_self _ (sq_nonneg _)).trans
    (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right h.le_a h.b h.le_b)

theorem PSD.factor (h : U.PSD) : ∀ i, 0 ≤ U.factor i
  | (false, false) => zero_le_one
  | (true, false) => h.a
  | (false, true) => h.b
  | (true, true) => h.det

theorem Small.factor (h : U.Small 1) : ∀ i, U.factor i ≤ 1
  | (false, false) => le_rfl
  | (true, false) => h.le_a
  | (false, true) => h.le_b
  | (true, true) => h.le_det

end Block

namespace Ray

theorem in_vec : ∀ d : Ray, d.vec.In S
  | axis i => by
    intro j
    by_cases e : j = i <;> simp [vec, e]
  | anti => by
    intro j
    fin_cases j <;> simp [vec, Block.ofEntries, S.add_mem]

theorem zero : ∀ d : Ray, d.vec.det = 0
  | axis i => by fin_cases i <;> simp [vec, Block.det, Block.a, Block.b, Block.x]
  | anti => by norm_num [vec, Block.det]

theorem diag_cost {x : ℝ} (h : x ∈ S)
    : |x| ∈ S ∧ ∃ d : Ray, |x| • d.vec = Block.ofEntries |x| |x| (-x) := by
  rcases le_total 0 x with p | p
  · rw [abs_of_nonneg p]
    exact ⟨h, .anti, by apply Block.ext <;> simp [vec]⟩
  · rw [abs_of_nonpos p]
    refine ⟨S.neg_mem h, .axis 2, ?_⟩
    apply Block.ext <;> simp [vec] <;> simp [Block.a, Block.b, Block.x]

end Ray

namespace Block

/-- A pencil may overshoot the diagonal by one step. -/
theorem diag_small {m n t : ℝ} (hm : 1 ≤ m) (mn : m ≤ n) (ht : 0 ≤ t)
    (endpt : t * (1 + m) ≤ n + m) {U : Block} (h : U.Small n)
    {V : Block} (hv : V = ofEntries |U.x| |U.x| (-U.x)) :
    (U + t • V).Small m := by
  subst V
  have p := abs_nonneg U.x
  have q : 0 ≤ t * |U.x| := mul_nonneg ht p
  have bound : t + m * |1 - t| ≤ n := by
    rcases le_total t 1 with l | l
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      nlinarith
    · rw [abs_of_nonpos (by linarith : 1 - t ≤ 0)]
      linarith
  have e : U.x + t * -U.x = (1 - t) * U.x := by ring
  have d := h.det
  unfold det at d
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    <;> simp only [det, add_a, add_b, add_x, smul_a, smul_b, smul_x, of_a, of_b, of_x,
      e, abs_mul]
  · exact add_nonneg h.a q
  · exact add_nonneg h.b q
  · nlinarith only [d, mul_nonneg h.a q, mul_nonneg h.b q,
      mul_nonneg ht (sq_nonneg U.x), congrArg (fun z => t ^ 2 * z) (sq_abs U.x)]
  · linarith only [h.left, mul_le_mul_of_nonneg_right bound p]
  · linarith only [h.right, mul_le_mul_of_nonneg_right bound p]


theorem factor_affine (U V : Block) (h : V.det = 0) (i : Mask)
    : U.factor i + (U + V + V).factor i = 2 * (U + V).factor i := by
  rcases i with ⟨_ | _, _ | _⟩ <;> simp only [factor, det, add_a, add_b, add_x]
  · ring
  · ring
  · ring
  · unfold det at h
    linarith

end Block

namespace Duo

variable {u v : Duo} {m n : ℝ}

theorem In.add (h : u.In S) (k : v.In S) : (u + v).In S := fun b => (h b).add (k b)

theorem Small.mono (h : u.Small n) (le : m ≤ n) : u.Small m := fun b => (h b).mono le

theorem Small.box (h : u.Small m) (k : u.In S) (le : 1 ≤ m) : u.Box S := ⟨k, h.mono le⟩

theorem Box.nonneg (h : u.Box S) (i) : 0 ≤ u.cap i :=
  mul_nonneg ((h.2 false).toPSD.factor _) ((h.2 true).toPSD.factor _)

theorem Box.cap_le (h : u.Box S) (i) : u.cap i ≤ 1 :=
  OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ((h.2 false).factor _)
    ((h.2 true).toPSD.factor _) ((h.2 true).factor _)

theorem Box.model (h : u.Box S) : -1 ≤ u.model := by
  unfold Duo.model
  linarith only [h.nonneg .X, h.nonneg .Y, h.nonneg .Z, h.cap_le .D]

theorem model_eq (u : Duo)
    : u.model
      = (u false).a * (u true).a + (u false).b * (u true).b - (u false).gap * (u true).gap := by
  change (u false).b * (u true).b + (u false).det * (u true).a + (u false).a * (u true).det
      - (u false).det * (u true).det
    = _
  unfold Block.gap
  ring

theorem Cost.mem (h : Cost S v) : v.In S := by
  rcases h with ⟨b, d, ht, _⟩
  intro a
  by_cases e : a = b
  · rw [cost, e, Pi.single_eq_same]
    exact d.in_vec.smul ht
  · rw [cost, Pi.single_eq_of_ne e]
    exact fun _ => S.zero_mem

theorem Cost.cap (h : Cost S v) (u : Duo) (i : Label)
    : u.cap i + (u + v + v).cap i = 2 * (u + v).cap i := by
  obtain @⟨b, d, t, _, _⟩ := h
  have z : (t • d.vec).det = 0 := by rw [Block.det_smul, d.zero, mul_zero]
  cases b <;> simp [Duo.cap, cost, Pi.add_apply]
  · rw [← add_mul, Block.factor_affine _ _ z, mul_assoc]
  · rw [← mul_add, Block.factor_affine _ _ z, mul_left_comm]

theorem Cost.model (h : Cost S v) (u : Duo) : u.model + (u + v + v).model = 2 * (u + v).model := by
  unfold Duo.model
  linarith only [h.cap u .X, h.cap u .Y, h.cap u .Z, h.cap u .D]

def Diagonal (u : Duo) : Prop := ∀ b, (u b).x = 0

/-- Subdivide so the last pencil step fits any positive margin. -/
theorem propagate (hm : 1 ≤ m) (mn : m < n)
    {P : Duo → Prop} (base : ∀ u : Duo, u.Box S → u.Diagonal → P u)
    (down : ∀ u v : Duo,
      Cost S v → u.In S → u.Small m → (u + v).Small m → (u + v + v).Small m → P (u + v) → P u)
    (hu : u.In S) (hs : u.Small n) : P u := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + m) / (n - m))
  have pos := sub_pos.mpr mn
  have np : 0 < (N : ℝ) := lt_trans (div_pos (by linarith) pos) hN
  have room := (div_lt_iff₀ pos).mp hN
  have move (b : Bool) (x : Duo) (hx : x.In S) (s : x.Small n)
      (next : ∀ y : Duo, y.In S → y.Small n → (y b).x = 0 → y (!b) = x (!b) → P y) : P x := by
    obtain ⟨ht, d, e⟩ := Ray.diag_cost (hx b).x
    let a := |(x b).x|
    let v := cost b d (a / N)
    have c : Cost S v := .step b d (S.div_mem ht (natCast_mem S N)) (by unfold a; positivity)
    let y (i : ℕ) := x + (i : ℝ) • v
    have step (i : ℕ) : y (i + 1) = y i + v := by simp [y, add_smul, add_assoc]
    have mem (i : ℕ) : (y i).In S := fun j => (hx j).add ((c.mem j).smul (natCast_mem S i))
    have at_b (i : ℕ) : y i b = x b + ((i : ℝ)/N) • (a • d.vec) := by
      simp only [y, v, cost, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_smul]
      rw [div_mul_eq_mul_div, mul_div_assoc]
    have off (i : ℕ) (j) (ne : j ≠ b) : y i j = x j := by simp [y, v, cost, ne]
    have safe (i : ℕ) (hi : i ≤ N + 1) : (y i).Small m := by
      intro j
      by_cases hb : j = b
      · rw [hb, at_b]
        refine Block.diag_small hm mn.le (by positivity) ?_ (s b) e
        have le : (i : ℝ) ≤ N + 1 := by exact_mod_cast hi
        rw [div_mul_eq_mul_div, div_le_iff₀ np]
        linarith only [room, mul_le_mul_of_nonneg_left hm np.le,
          mul_le_mul_of_nonneg_right le (show 0 ≤ 1 + m by linarith)]
      · rw [off i j hb]
        exact (s j).mono mn.le
    have last : P (y N) := by
      have atN : y N b = x b + Block.ofEntries a a (-(x b).x) := by
        rw [at_b, div_self np.ne', one_smul, show a • d.vec = _ from e]
      have z : (y N b).x = 0 := by simp [atN]
      refine next _ (mem N) (fun j => ?_) z (off _ _ (by simp))
      by_cases h : j = b
      · subst j
        have k := safe N (Nat.le_succ _) b
        exact ⟨k.toPSD, by simpa [z] using k.left, by simpa [z] using k.right⟩
      rw [off N j h]
      exact s j
    have p : P (y 0) := by
      refine Nat.decreasingInduction (motive := fun i _ => P (y i)) ?_ last (Nat.zero_le N)
      intro i hi h
      rw [step] at h
      apply down _ _ c (mem i) (safe i (hi.le.trans (Nat.le_succ _))) _ _ h
      · rw [← step]; exact safe _ (Nat.succ_le_succ hi.le)
      · rw [← step, ← step]; exact safe _ (Nat.succ_le_succ hi)
    simpa [y] using p
  refine move false u hu hs fun x hx s l _ => move true x hx s fun y hy t r eq =>
    base _ (t.box hy (hm.trans mn.le)) ?_
  rintro (_|_)
  · change y false = x false at eq
    rw [eq, l]
  · exact r


end Duo

end OAI.NumberTheory.BSD.RADCOM.C05.Four
