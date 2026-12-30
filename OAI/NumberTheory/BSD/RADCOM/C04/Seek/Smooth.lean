/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.SmoothDef
public import OAI.NumberTheory.BSD.RADCOM.ALE
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Discrete
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Smoothing inequalities and saturation

A decreasing function that has smoothed upper bound and pointwise lower
bound by the same exponential function must agree with it (asymptotically).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find
open Real Set Filter Topology

variable {b d : ℕ} {f g : ℝ → ℝ} {z x : ℝ}

lemma sweep_add :
    sweep b (fun t => f t + g t) z = sweep b f z + sweep b g z := by
  simp [sweep, Finset.sum_add_distrib, add_div]

lemma sweep_mul :
    sweep b (fun t => x * f t) z = x * sweep b f z := by
  simp [sweep, ← Finset.mul_sum, mul_div_assoc]

lemma sweep_const :
    sweep b (fun _ => x) z = b * x := by
  simp only [sweep, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow]
  rcases eq_or_ne (b : ℝ) 0 with h | h
  · simp [h]
  · field_simp

lemma sweep_mono (h : ∀ t ∈ Icc z (z+b), f t ≤ g t) :
    sweep b f z ≤ sweep b g z := by
  unfold sweep
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l hl => h _ ?_) (by positivity)
  have hl' : (l:ℝ)+1 ≤ (b:ℝ)^2 := by exact_mod_cast Finset.mem_range.mp hl
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl ?_⟩
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by rwa [← sq])

lemma smooth_zero : smooth b 0 f = f := rfl

lemma smooth_succ : smooth b (d+1) f = sweep b (smooth b d f) := rfl

lemma smooth_succ' : smooth b (d+1) f = smooth b d (sweep b f) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [smooth_succ, ih, smooth_succ]

lemma smooth_add :
    smooth b d (fun t => f t + g t) z = smooth b d f z + smooth b d g z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [smooth_succ, smooth_succ, smooth_succ, funext @ih, sweep_add]

lemma smooth_mul :
    smooth b d (fun t => x * f t) z = x * smooth b d f z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [smooth_succ, smooth_succ, funext @ih, sweep_mul]

lemma smooth_const :
    smooth b d (fun _ => x) z = (b:ℝ)^d * x := by
  induction d generalizing z with
  | zero => simp [smooth_zero]
  | succ d ih =>
    rw [smooth_succ, funext @ih, sweep_const, pow_succ', mul_assoc]

lemma smooth_mono (h : ∀ t ∈ Icc z (z+d*b), f t ≤ g t) :
    smooth b d f z ≤ smooth b d g z := by
  induction d generalizing z with
  | zero => exact h z (by simp)
  | succ d ih =>
    rw [smooth_succ, smooth_succ]
    refine sweep_mono fun t ht => ih fun u hu => h u ⟨ht.1.trans hu.1, hu.2.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) _, ← add_assoc]
    exact add_le_add ht.2 le_rfl

lemma smooth_nonneg (h : ∀ t, 0 ≤ f t) :
    0 ≤ smooth b d f z := by
  simpa [smooth_const] using
    smooth_mono (d := d) (b := b) (z := z) (f := fun _ => 0) (fun t _ => h t)

variable {ι : Type*} {r s : ι → ℝ → ℝ} {l : Filter ι}

lemma smooth_ale (h : ∀ t, (fun i => r i t) ≤ᵃ[l] (fun i => s i t)) :
    (fun i => smooth b d (r i) z) ≤ᵃ[l] (fun i => smooth b d (s i) z) := by
  induction d generalizing z with
  | zero => exact h z
  | succ d ih =>
    simp_rw [smooth_succ, sweep, div_eq_mul_inv]
    exact (ALE.sum fun _ _ => ih).mul_const (by positivity)

lemma smooth_tendsto (h : ∀ t, Tendsto (fun i => r i t) l (𝓝 (f t))) :
    Tendsto (fun i => smooth b d (r i) z) l (𝓝 (smooth b d f z)) := by
  induction d generalizing z with
  | zero => exact h z
  | succ d ih =>
    simp_rw [smooth_succ, sweep]
    exact (tendsto_finsetSum _ fun _ _ => ih).div_const _

/-- The right endpoint sum for exp (-x) on [0,b] with mesh 1/b. -/
private def factor (b : ℕ) : ℝ := sweep b (fun t => exp (-t)) 0

private lemma sweep_exp (p : ℝ) :
    sweep b (fun t => exp (-t) * p) z = exp (-z) * (factor b * p) := by
  simp only [sweep, factor, zero_add, neg_add, exp_add, ← Finset.sum_mul,
    ← Finset.mul_sum, div_mul_eq_mul_div, mul_div_assoc, mul_assoc]

private lemma factor_tendsto :
    Tendsto factor atTop (𝓝 1) := by
  have integral : Tendsto (fun b : ℕ => 1 - exp (-(b : ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  have lower := integral.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at lower
  have bounds : ∀ᶠ b : ℕ in atTop,
      1 - exp (-(b : ℝ)) ∈ Icc (factor b) (factor b + 1 / b) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    have anti : Antitone (fun x : ℝ => exp (-x)) :=
      fun _ _ h => exp_le_exp.mpr (neg_le_neg h)
    have h := right_sum_bounds b (b ^ 2) anti (exp_pos _).le
    have width : ((b ^ 2 : ℕ) : ℝ) / b = b := by
      rw [Nat.cast_pow, sq, mul_div_cancel_right₀ _ (by positivity)]
    simpa only [factor, sweep, zero_add, width, intervalIntegral.integral_comp_neg exp,
      integral_exp, neg_zero, exp_zero] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower integral
    (bounds.mono fun _ h => sub_le_iff_le_add.mpr h.2) (bounds.mono fun _ h => h.1)

lemma smooth_exp_tendsto (p : ℝ) :
    Tendsto (fun b => smooth b d (fun t => exp (-t) * p) z)
      atTop (𝓝 (exp (-z) * p)) := by
  have iter (b : ℕ) :
      smooth b d (fun t => exp (-t) * p) z = exp (-z) * (factor b ^ d * p) := by
    induction d generalizing z with
    | zero => simp [smooth_zero]
    | succ d ih =>
      rw [smooth_succ, funext @ih, sweep_exp, ← mul_assoc _ _ p, pow_succ']
  simp_rw [iter]
  simpa using tendsto_const_nhds.mul ((factor_tendsto.pow d).mul tendsto_const_nhds)

namespace Offer

variable {p a : ℝ}

lemma iff :
    Offer l d r p ↔ ∀ z,
      (fun w => smooth w.1 d (r w.2) z) ≤ᵃ[atTop.curry l]
        (fun _ => exp (-z) * p) :=
  Iff.rfl

lemma add (h : Offer l d r p) (k : Offer l d s a) :
    Offer l d (fun i t => r i t + s i t) (p+a) := by
  refine iff.mpr fun z => ?_
  simpa only [smooth_add, mul_add] using (iff.mp h z).add (iff.mp k z)

lemma of_ale (h : Offer l d s p)
    (hr : ∀ t, (fun i => r i t) ≤ᵃ[l] (fun i => s i t)) :
    Offer l d r p :=
  iff.mpr fun z => ALE.trans
    (ALE.curry (.of_forall fun _ => smooth_ale hr)) (iff.mp h z)

lemma closed {κ : Type*} {m : Filter κ} [m.NeBot] {q : κ → ℝ}
    (tend : Tendsto q m (𝓝 p)) (h : ∀ j, Offer l d r (q j)) :
    Offer l d r p :=
  iff.mpr fun z => ALE.const_right_limit (tendsto_const_nhds.mul tend)
    (.of_forall fun j => iff.mp (h j) z)

lemma exponential (p : ℝ) :
    Offer l d (fun _ z => exp (-z) * p) p :=
  iff.mpr fun _ => (smooth_exp_tendsto p).ale.curry_fst

/-- Lower bound on smoothing when positive on an interval. -/
private lemma smooth_lower (m : ℕ) (hm : m ≤ b^2)
    (hf : ∀ t, 0 ≤ f t)
    (h : ∀ t ∈ Icc z (z + d * (m / (b:ℝ))), a ≤ f t) :
    (m / (b:ℝ))^d * a ≤ smooth b d f z := by
  induction d generalizing z with
  | zero => simpa [smooth_zero] using h z (by simp)
  | succ d ih =>
    rw [smooth_succ, sweep, pow_succ', mul_assoc, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hm) (fun _ _ _ => smooth_nonneg hf))
    rw [← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const, Finset.card_range m]
    refine Finset.sum_le_sum fun j hj => ih fun t ht =>
      h t ⟨(le_add_of_nonneg_right (by positivity)).trans ht.1, ht.2.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((d:ℝ)*_), ← add_assoc]
    gcongr
    exact_mod_cast Finset.mem_range.mp hj

theorem saturate (h : Offer l d r p)
    (lower : ∀ t, (fun _ => exp (-t) * p) ≤ᵃ[l] (fun i => r i t))
    (anti : ∀ᶠ i in l, Antitone (r i)) :
    Tendsto (fun i => r i z) l (𝓝 (exp (-z) * p)) := by
  apply (lower z).tendsto
  intro ε hε
  let w i t := max (r i t + exp (-t) * (-p)) 0
  have zero : Offer l d w 0 := by
    rw [← add_neg_cancel p]
    refine (h.add (exponential (-p))).of_ale fun t => ?_
    change (fun i => max (r i t + exp (-t) * (-p)) 0) ≤ᵃ[l] _
    intro a ha
    filter_upwards [lower t a ha] with i hi
    rw [mul_neg]
    exact max_le (le_add_of_nonneg_right ha.le) (by linarith only [hi])
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun t => exp (-t) * p) z by fun_prop) _ (half_pos hε)
  obtain ⟨k, hk⟩ := exists_nat_gt ((d:ℝ) / δ)
  have hk0 : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have hk' : 0 < k := by exact_mod_cast hk0
  let y := z - d / (k:ℝ)
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and (zero y ((1/(k:ℝ))^d * (ε/2)) (by positivity)))
  have hm' : 1 ≤ m := (hm m le_rfl).1
  let b := m * k
  have hb : m ≤ b := Nat.le_mul_of_pos_right m hk'
  have rat : m / (b:ℝ) = 1/k := by dsimp [b]; push_cast; field_simp
  filter_upwards [(hm b hb).2, anti] with i hi hai
  have bd : (m / (b:ℝ))^d * (r i z - exp (-z) * p - ε/2) ≤ smooth b d (w i) y := by
    apply smooth_lower m (hb.trans (Nat.le_self_pow (by decide) _))
      (fun _ => le_max_right ..)
    rw [rat, mul_one_div, show y + d / (k:ℝ) = z from sub_add_cancel ..]
    intro t ht
    have near : dist t z < δ := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (sub_le_comm.mp ht.1).trans_lt ((div_lt_iff₀' hk0).mpr ((div_lt_iff₀ hδ).mp hk))
    have hd := hc near
    rw [Real.dist_eq, abs_lt] at hd
    refine le_trans ?_ (le_max_left ..)
    linarith only [hai ht.2, hd.2]
  rw [mul_zero, zero_add] at hi
  rw [rat] at bd
  have := le_of_mul_le_mul_left (bd.trans hi) (by positivity)
  linarith only [this]

end Offer
end OAI.NumberTheory.BSD.RADCOM.Find
