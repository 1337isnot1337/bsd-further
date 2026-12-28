/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Midpoint calculus on rational rays

Elementary lemmas passing from a midpoint convexity hypothesis on an
upper ray in ℚ to full chord inequalities and one-sided slopes. Includes
the equality case for affine interpolation. For use with ranks, calls,
and degree functions in the BSD argument.
-/

public section
open Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM

/-- Secant through 0 on the discrete grid, unnormalized. -/
theorem nat_secant_le (f : ℕ → ℝ) (h : ∀ n, f (n + 1) + f (n + 1) ≤ f n + f (n + 2))
    : ∀ {m n : ℕ}, m ≤ n → n * (f m - f 0) ≤ m * (f n - f 0) := by
  intro m n hmn
  let slope (i : ℕ) := f (i + 1) - f i
  have mono : Monotone slope :=
    monotone_nat_of_le_succ fun n => by
      dsimp only [slope]
      linear_combination h n
  have telescope (a k : ℕ) : ∑ i ∈ Finset.range k, slope (a + i) = f (a + k) - f a := by
    simpa only [slope, Nat.add_assoc, Nat.add_zero] using
      Finset.sum_range_sub (fun i => f (a + i)) k
  -- The slope at m bounds the prefix from above and the following interval from below.
  have firstSlopes : f m - f 0 ≤ (m : ℝ) * slope m := by
    calc
      f m - f 0 = ∑ i ∈ Finset.range m, slope i := by
        simpa only [Nat.zero_add] using (telescope 0 m).symm
      _ ≤ _ := by
        simpa only [Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_card_nsmul (Finset.range m) slope (slope m)
            (fun i hi => mono (Finset.mem_range.mp hi).le)
  have tail : ((n - m : ℕ) : ℝ) * slope m ≤ f n - f m := by
    simpa only [Finset.card_range, nsmul_eq_mul, telescope, Nat.add_sub_of_le hmn] using
      Finset.card_nsmul_le_sum (Finset.range (n - m)) (fun i => slope (m + i)) (slope m)
        (fun i _ => mono (Nat.le_add_right m i))
  have hp := mul_le_mul_of_nonneg_left firstSlopes (Nat.cast_nonneg (α := ℝ) (n - m))
  have ht := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α := ℝ) m)
  rw [Nat.cast_sub hmn] at hp ht
  linear_combination hp + ht

variable {f : ℚ → ℝ} {a x y z : ℚ}

/-- Midpoint convex on `[a,∞)`. -/
@[expose]
def MidConvex (a : ℚ) (f : ℚ → ℝ) : Prop :=
  ∀ ⦃x t : ℚ⦄, a ≤ x → 0 < t → f (x + t) + f (x + t) ≤ f x + f (x + t + t)

/-- Chord inequality. -/
theorem MidConvex.chord (h : MidConvex a f) (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    : (z - (x : ℝ)) * (f y - f x) ≤ (y - (x : ℝ)) * (f z - f x) := by
  obtain rfl | hxz := (hxy.trans hyz).eq_or_lt
  · obtain rfl := hxy.antisymm hyz
    exact le_rfl
  have ez := sub_pos.mpr hxz
  let q := (y - x) / (z - x)
  have qp : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) ez.le
  have qu : q ≤ 1 := (div_le_one ez).mpr (sub_le_sub_right hyz _)
  let m := q.num.toNat
  let n := q.den
  have np : (0 : ℚ) < n := by exact_mod_cast q.den_pos
  have qmn : (m : ℚ) / n = q := by
    have mq : (m : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr qp)
    rw [mq]
    exact q.num_div_den
  have mn : m ≤ n := by
    have hm := (div_le_one np).mp (qmn ▸ qu)
    exact_mod_cast hm
  let t := (z - x) / n
  have tp : 0 < t := div_pos ez np
  have nz : n * t = z - x := mul_div_cancel₀ _ np.ne'
  have my : m * t = y - x := by
    calc
      _ = (m : ℚ) / n * (z - x) := by dsimp only [t]; ring
      _ = _ := qmn ▸ div_mul_cancel₀ _ ez.ne'
  let F := fun i : ℕ => f (x + i * t)
  have hf (i) : F (i + 1) + F (i + 1) ≤ F i + F (i + 2) := by
    have u : a ≤ x + i * t := hx.trans (le_add_of_nonneg_right (by positivity))
    simpa only [F, show i + 2 = i + 1 + 1 from rfl, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ← add_assoc]
      using h u tp
  have H := nat_secant_le F hf mn
  dsimp only [F] at H
  rw [my, nz, add_sub_cancel, add_sub_cancel, Nat.cast_zero, zero_mul, add_zero] at H
  have my' : (m : ℝ) * t = y - (x : ℝ) := by exact_mod_cast my
  have nz' : (n : ℝ) * t = z - (x : ℝ) := by exact_mod_cast nz
  rw [← my', ← nz']
  linear_combination (t:ℝ) * H

theorem MidConvex.adjacent (h : MidConvex a f) (hx : a ≤ x) (hxy : x < y) (hyz : y < z)
    : (f y - f x) / (y - (x : ℝ)) ≤ (f z - f y) / (z - (y : ℝ)) := by
  rw [div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr hxy) (by exact_mod_cast sub_pos.mpr hyz)]
  linear_combination h.chord hx hxy.le hyz.le

theorem MidConvex.left_deriv (h : MidConvex a f) (hx : a < x)
    : ∃ d : ℝ, Tendsto (fun t => (f x - f (x - t)) / t) (𝓝[>] (0:ℚ)) (𝓝 d) := by
  let r := x - a
  have rp : 0 < r := sub_pos.mpr hx
  refine ⟨_, AntitoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.mpr rp) ?_ ?_⟩
  · rintro s ⟨sp, _⟩ t ⟨tp, tr⟩ st
    have xt : a ≤ x - t := le_sub_comm.mp tr.le
    dsimp only
    rw [div_le_div_iff₀ (by exact_mod_cast tp) (by exact_mod_cast sp)]
    have h₁ := h.chord xt (sub_le_sub_left st x) (sub_le_self x sp.le)
    push_cast at h₁
    linear_combination h₁
  · refine ⟨f (x + 1) - f x, ?_⟩
    rintro _ ⟨t, ⟨tp, tr⟩, rfl⟩
    have xt : a ≤ x - t := le_sub_comm.mp tr.le
    have h₁ := h.adjacent xt (sub_lt_self x tp) (lt_add_one x)
    push_cast at h₁
    simpa only [sub_sub_cancel, add_sub_cancel_left, div_one] using h₁

/-- Affine on a rational half-line, tested at midpoint steps. -/
@[expose]
def MidAffine (a : ℚ) (f : ℚ → ℝ) : Prop :=
  ∀ ⦃x t : ℚ⦄, a ≤ x → 0 < t → f (x + t) + f (x + t) = f x + f (x + t + t)

theorem MidAffine.chord (h : MidAffine a f) (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    : (z - (x : ℝ)) * (f y - f x) = (y - (x : ℝ)) * (f z - f x) := by
  have hp : MidConvex a f := fun _ _ u v => (h u v).le
  have hm : MidConvex a (fun t => - f t) := by
    intro x t u v
    rw [← neg_add, ← neg_add, h u v]
  exact le_antisymm (hp.chord hx hxy hyz) (by linear_combination hm.chord hx hxy hyz)

theorem MidAffine.eq (h : MidAffine a f) (hx : a ≤ x) (hy : a ≤ y)
    : f y = f x + (y - (x : ℝ)) * (f (x + 1) - f x) := by
  -- Read all three values on the same chord, regardless of their order.
  let b := max y (x + 1)
  have hstep : x < x + 1 := lt_add_one x
  have hxb : x + 1 ≤ b := le_max_right _ _
  have hab : a < b := (hx.trans_lt hstep).trans_le hxb
  have hb : (b : ℝ) - a ≠ 0 := (sub_pos.mpr (by exact_mod_cast hab)).ne'
  have at_x := h.chord le_rfl hx (hstep.le.trans hxb)
  have at_y := h.chord le_rfl hy (le_max_left y (x + 1))
  have at_step := h.chord le_rfl (hx.trans hstep.le) hxb
  push_cast at at_step
  apply mul_left_cancel₀ hb
  linear_combination at_y - at_x - (y - (x : ℝ)) * (at_step - at_x)

theorem MidAffine.eq_zero (h : MidAffine a f) (h0 : a ≤ 0) (hy : a ≤ y)
    : f y = f 0 + y * (f 1 - f 0) := by
  simpa using h.eq h0 hy

/-- Affine interpolation on a rational ray. -/
theorem affine_q
    (f : ℚ → ℝ) (h : ∀ x y : ℚ, 0 ≤ x → 0 < y → f x + f (x + y + y) = f (x + y) + f (x + y))
    {t : ℚ} (ht : 0 ≤ t)
    : f t = f 0 + t * (f 1 - f 0) :=
  MidAffine.eq_zero (a := 0) (fun x y u v => (h x y u v).symm) le_rfl ht

end OAI.NumberTheory.BSD.RADCOM
