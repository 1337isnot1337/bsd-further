/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Geo.Laser

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

inductive Turn | take | keep | emit

def buckets (w : ℕ) := ⌈r.rate * w⌉₊

/-- For each axis, how the two registers exchange bits: into main, to
extra, or neither. Computed from main width; independent of data. -/
def turn (w : ℕ) :=
  if r.buckets w < p.A then Turn.take
  else if r.buckets w > 4*p.A then Turn.emit
  else Turn.keep

def Turn.main (t : Turn) (m : ℕ) :=
  match t with
  | .take => 2*m
  | .keep => m
  | .emit => (m+1)/2

def Turn.extra (t : Turn) (n : ℕ) :=
  match t with
  | .take => (n+1)/2
  | .keep => n
  | .emit => 2*n

/-- Main register size (polynomial state count). -/
def width : ℕ → ℕ
  | 0 => p.A
  | i+1 => (r.turn (width i)).main (r.buckets (width i))

/-- Extra register size (initially for bypass data). -/
def depth : ℕ → ℕ
  | 0 => r.bypass
  | i+1 => (r.turn (r.width i)).extra (depth i)

def mode (i) := r.turn (r.width i)

theorem buckets_range (w : ℕ) :
    r.rate * w ≤ (r.buckets w : ℝ) ∧ (r.buckets w : ℝ) < r.rate*w + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by grows)⟩

theorem width_range (i) : p.A ≤ r.width i ∧ r.width i ≤ 4*p.A := by
  induction i with
  | zero => rw [width]; omega
  | succ i ih =>
    have l : p.A ≤ 2*r.buckets (r.width i) := by
      cash only [ih, (r.buckets_range (r.width i)).1,
        mul_le_mul_of_nonneg_right r.rate_rule.1 (Nat.cast_nonneg (r.width i))]
    have u : r.buckets (r.width i) ≤ 8*p.A := by
      cash only [ih, (r.buckets_range (r.width i)).2,
        mul_le_mul_of_nonneg_right r.rate_rule.2 (Nat.cast_nonneg (r.width i))]
    rw [width,turn]
    split_ifs <;> dsimp [Turn.main] <;> omega

@[scoped lcash_rule] theorem width_rule (i) :
    (p.A : ℝ) ≤ (r.width i : ℝ) ∧ (r.width i : ℝ) ≤ 4*p.A :=
  by exact_mod_cast r.width_range i

instance (i) : NeZero (r.width i) := ⟨by grows⟩

theorem width_succ (i) :
    r.width (i+1) = (r.mode i).main (r.buckets (r.width i)) :=
  by rw [width,mode]

theorem depth_succ (i) : r.depth (i+1) = (r.mode i).extra (r.depth i) :=
  by rw [depth,mode]

theorem buckets_amp (i) :
    (r.buckets (r.width i) : ℝ) + 1 ≤ (r.t/r.u) * r.width i := by
  have := mul_le_mul_of_nonneg_right r.rate_le (Nat.cast_nonneg (r.width i))
  have : 3 ≤ (3/(p.A : ℝ)) * r.width i := by
    cash only [p.A_pos',r.width_rule i]
  cash [(r.buckets_range (r.width i)).2]

theorem buckets_le (h : r.rate ≤ 1) (w) : r.buckets w ≤ w :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) h)

theorem no_emit (h : r.rate ≤ 1) (i) : r.mode i ≠ .emit := by
  have := (r.buckets_le h (r.width i)).trans (r.width_range i).2
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

theorem no_take (h : 1 ≤ r.rate) (i) : r.mode i ≠ .take := by
  have : p.A ≤ r.buckets (r.width i) := by
    exact_mod_cast (r.width_rule i).1.trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) h).trans
        (r.buckets_range (r.width i)).1)
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

def capacity (i : ℕ) : ℝ := r.width i * (r.depth i : ℝ)

/-- Below rate one, omit the last extra-register value when counting capacity.
Then halving the depth rounds down after this correction. At higher rates
only the main register can be halved, and the bucket bound covers its rounding. -/
private def correction : ℕ := if r.rate < 1 then 1 else 0

private theorem capacity_step (i) :
    r.width (i + 1) * (r.depth (i + 1) - r.correction) ≤
      (r.buckets (r.width i) + 1) * (r.depth i - r.correction) := by
  rw [width_succ, depth_succ]
  cases e : r.mode i with
  | take =>
    have h : r.rate < 1 := lt_of_not_ge fun le => r.no_take le i e
    simp only [Turn.main, Turn.extra, correction, ite_eq_left h]
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
  | keep =>
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  | emit =>
    have h : ¬ r.rate < 1 := fun lt => r.no_emit lt.le i e
    simp only [Turn.main, Turn.extra, correction, ite_eq_right h, Nat.sub_zero]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem corrected_capacity (i) :
    (r.width i : ℝ) * ↑(r.depth i - r.correction) ≤ p.A * (r.bypass * (r.t / r.u) ^ i) := by
  induction i with
  | zero =>
    simp only [width, depth, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _)
  | succ i ih =>
    calc
      _ ≤ ((r.buckets (r.width i) : ℝ) + 1) * ↑(r.depth i - r.correction) := by
        exact_mod_cast r.capacity_step i
      _ ≤ (r.t / r.u) * (r.width i * (↑(r.depth i - r.correction) : ℝ)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (r.buckets_amp i) (Nat.cast_nonneg _)
      _ ≤ (r.t / r.u) * (p.A * (r.bypass * (r.t / r.u) ^ i)) :=
        mul_le_mul_of_nonneg_left ih (div_pos r.t_pos r.u_pos).le
      _ = _ := by
        rw [pow_succ]
        ac_rfl

theorem capacity_bound (i) :
    r.capacity i ≤ p.A * (r.bypass * (r.t/r.u)^i) + 4*(i:ℝ)*(p.A : ℝ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [capacity, width, depth]
  -- Restore at most one row of the final width, irrespective of the number of steps.
  have h : r.depth i ≤ r.depth i - r.correction + 1 := by
    unfold correction
    split <;> omega
  calc
    _ ≤ (r.width i : ℝ) * (↑(r.depth i - r.correction) + 1) := by
      unfold capacity
      exact_mod_cast Nat.mul_le_mul_left (r.width i) h
    _ ≤ _ := by
      rw [mul_add, mul_one]
      refine add_le_add (r.corrected_capacity i) ((r.width_rule i).2.trans ?_)
      exact_mod_cast Nat.mul_le_mul_right p.A (Nat.le_mul_of_pos_right 4 hi)

/-- Final capacity (hence maximum load per y tile in assignment before
phases) has plenty of slack relative to palette size. -/
theorem load_bound : r.capacity p.e.d ≤ p.e.s^80000 * r.I := by
  have h := (mul_le_mul_of_nonneg_right r.bypass_rule' (by grows)).trans r.reserve
  grows [h,r.capacity_bound p.e.d]

end Rise
end OAI.NumberTheory.EllipticRank.Geo
