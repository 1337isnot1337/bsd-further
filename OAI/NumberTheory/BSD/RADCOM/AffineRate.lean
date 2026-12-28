/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.Amortize
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Affine rates

Flow degrees and costs of stable strips both have translation-invariant
increments. After subtracting the initial value, each is a monotone additive
map `g` on the reals. Additivity gives `g q = q * g 1` for every rational
`q`. Approximating each real number by rationals from below and above
then gives the same formula by monotonicity.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

@[expose] def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v - u)

namespace HasRate
variable {f g : ℝ → ℝ} {s t : ℝ} (hf : HasRate f s)

theorem const (c : ℝ) : HasRate (fun _ ↦ c) 0 :=
  fun _ _ ↦ by simp

/-- An upper bound by a line on a positive ray bounds the slope. -/
theorem slope_le {a r b s : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → a + t * r ≤ b + t * s) : r ≤ s :=
  le_of_amortized (b - a) fun n _ ↦ by linarith only [h n n.cast_nonneg]

/-- The bound in the other direction of the line gives the reverse inequality. -/
theorem slope_eq {a r b s : ℝ}
    (h : ∀ t : ℝ, a + t * r ≤ b + t * s) : r = s := by
  refine le_antisymm (slope_le (fun t _ => h t)) ?_
  apply slope_le (a := a) (b := b)
  intro t _
  linarith only [h (-t)]

include hf

theorem eq (x : ℝ) : f x = s * x + f 0 := by linarith only [hf 0 x]

theorem add (hg : HasRate g t) : HasRate (fun x ↦ f x + g x) (s + t) := by
  intro x y
  linarith only [hf x y, hg x y]

theorem sub (hg : HasRate g t) : HasRate (fun x ↦ f x - g x) (s - t) := by
  intro x y
  linarith only [hf x y, hg x y]

theorem cong (e : ∀ x, f x = g x) : HasRate g s :=
  fun x y ↦ by rw [← e, ← e, hf x y]

theorem eq_of_le (hg : HasRate g t) (h : ∀ x, f x ≤ g x) : s = t := by
  refine slope_eq (a := f 0) (b := g 0) ?_
  intro x
  simpa only [hf.eq x, hg.eq x, add_comm, mul_comm] using h x

theorem const_of_nonneg (h : ∀ x, 0 ≤ f x) (x y : ℝ) : f x = f y :=
  sub_eq_zero.mp (by rw [hf y x, ← (const 0).eq_of_le hf h, zero_mul])

omit hf

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {s : ι → ℝ} (A : Finset ι)
    (h : ∀ i ∈ A, HasRate (f i) (s i)) :
    HasRate (fun x ↦ ∑ i ∈ A, f i x) (∑ i ∈ A, s i) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi ↦ h i hi x y)

/-- A monotone function whose forward increments depend only on their length is affine. -/
theorem of_incr (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x + d) - f x = f (y + d) - f y) :
    HasRate f (f 1 - f 0) := by
  let g : ℝ →+ ℝ := {
    toFun x := f x - f 0
    map_zero' := sub_self _
    map_add' x y := by
      rcases le_total 0 y with h | h
      · have e := inc y h x 0
        rw [zero_add] at e
        linarith only [e]
      · have e := inc (-y) (neg_nonneg.mpr h) (x + y) y
        rw [add_neg_cancel_right, add_neg_cancel] at e
        linarith only [e]
  }
  have gm : Monotone g := fun _ _ h => sub_le_sub_right (mon h) _
  have on_rat (q : ℚ) : g q = q * g 1 := by
    simpa only [smul_eq_mul, mul_one] using map_ratCast_smul g ℝ ℝ q 1
  have linear (x : ℝ) : g x = x * g 1 := by
    apply le_antisymm
    · obtain ⟨q, _, hq, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
      refine ge_of_tendsto' (lim.mul_const (g 1)) fun n ↦ ?_
      simpa only [on_rat] using gm (hq n).le
    · obtain ⟨q, _, hq, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
      refine le_of_tendsto' (lim.mul_const (g 1)) fun n ↦ ?_
      simpa only [on_rat] using gm (hq n).le
  intro x y
  calc
    f y - f x = g y - g x := (sub_sub_sub_cancel_right _ _ (f 0)).symm
    _ = g (y - x) := (map_sub g y x).symm
    _ = (f 1 - f 0) * (y - x) := (linear _).trans (mul_comm _ _)

end HasRate

end OAI.NumberTheory.BSD.RADCOM
