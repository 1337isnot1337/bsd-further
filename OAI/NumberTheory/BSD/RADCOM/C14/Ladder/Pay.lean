/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Steps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Signed step-function integration

`pay f` is an integral with both tail values subtracted (before zero on
the left and after zero on the right). It applies, for example, to any
step function. Thus

* pays zero on constants
* pays `a` on 1{x ≤ a}
* the pay of the survival function of a score distribution on a finite
  set is its mean.

It is convenient to extend arbitrarily, linearly to all functions.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Set Filter Topology MeasureTheory

variable {f g : ℝ → ℝ} {c d : ℝ}

-- It suffices to cut off both tails at a common radius.
private def Pays (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∀ᶠ t in atTop, IntervalIntegrable f volume (-t) t ∧
    c = (-t) * f (-t) + (∫ x in (-t)..t, f x) - t * f t

private theorem exists_pay : ∃ p : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ ⦃f c⦄, Pays f c → p f = c := by
  -- Extend zero on the graph, prescribing -1 on the vertical unit vector.
  let G : Submodule ℝ ((ℝ → ℝ) × ℝ) := {
    carrier := {x | Pays x.1 x.2}
    zero_mem' := by
      refine .of_forall fun t => ⟨intervalIntegrable_const, ?_⟩
      simp
    add_mem' := by
      rintro ⟨f, c⟩ ⟨g, d⟩ (hf : Pays f c) (hg : Pays g d)
      change Pays (f + g) (c + d)
      filter_upwards [hf, hg] with t hf hg
      refine ⟨hf.1.add hg.1, ?_⟩
      simp only [Pi.add_apply, intervalIntegral.integral_add hf.1 hg.1, hf.2, hg.2]
      ring
    smul_mem' := by
      rintro r ⟨f, c⟩ (hf : Pays f c)
      change Pays (r • f) (r • c)
      filter_upwards [hf] with t hf
      refine ⟨hf.1.const_mul _, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul, hf.2]
      ring
  }
  have hv : ((0, 1) : (ℝ → ℝ) × ℝ) ∉ G := by
    intro h
    obtain ⟨t, -, e⟩ := (show Pays 0 1 from h).exists
    simp at e
  obtain ⟨L, hL, hv⟩ := (0 : G →ₗ[ℝ] ℝ).exists_extend_of_notMem hv (-1)
  refine ⟨L.comp (LinearMap.inl ℝ _ _), fun f c h => ?_⟩
  have e : L (f, c) = 0 := DFunLike.congr_fun hL ⟨(f, c), h⟩
  change L (f, 0) = c
  rw [show (f, (0 : ℝ)) = (f, c) - c • ((0, 1) : (ℝ → ℝ) × ℝ) by simp, map_sub, e,
    map_smul, hv]
  simp

public section

def pay (f : ℝ → ℝ) : ℝ := exists_pay.choose f

theorem pay_congr (h : ∀ t, f t = g t) : pay f = pay g := congrArg pay (funext h)

theorem pay_add (f g : ℝ → ℝ) : pay (fun t => f t + g t) = pay f + pay g :=
  map_add exists_pay.choose f g

theorem pay_sub (f g : ℝ → ℝ) : pay (fun t => f t - g t) = pay f - pay g :=
  map_sub exists_pay.choose f g

theorem pay_const_mul (c : ℝ) (f : ℝ → ℝ) : pay (fun t => c * f t) = c * pay f :=
  map_smul exists_pay.choose c f

theorem pay_mul_const (f : ℝ → ℝ) (c : ℝ) : pay (fun t => f t * c) = pay f * c := by
  simp only [mul_comm _ c, pay_const_mul]

theorem pay_div (f : ℝ → ℝ) (c : ℝ) : pay (fun t => f t / c) = pay f / c := by
  simp only [div_eq_mul_inv, pay_mul_const]

theorem pay_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    : pay (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, pay (f i) :=
  (pay_congr (g := ∑ i ∈ s, f i) fun _ => (Finset.sum_apply _ _ _).symm).trans
    (map_sum exists_pay.choose _ _)

variable {a b : ℝ}

theorem integral_congr_Ioc (hab : a ≤ b) (h : EqOn f g (Ioc a b))
    : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_fun measurableSet_Ioc h

theorem integral_flat (hab : a ≤ b) (h : EqOn f (fun _ => c) (Ioc a b))
    : ∫ x in a..b, f x = (b - a) * c :=
  (integral_congr_Ioc hab h).trans (intervalIntegral.integral_const c)

theorem integrable_flat (hab : a ≤ b) (h : EqOn f (fun _ => c) (Ioc a b))
    : IntervalIntegrable f volume a b :=
  IntervalIntegrable.congr (by rw [uIoc_of_le hab]; exact h.symm) intervalIntegrable_const

theorem pay_eq
    (hi : IntervalIntegrable f volume a b) (ha : ∀ t ≤ a, f t = c) (hb : ∀ t, b < t → f t = d)
    : pay f = a * c + (∫ t in a..b, f t) - b * d := by
  apply exists_pay.choose_spec
  unfold Pays
  filter_upwards [eventually_ge_atTop (-a), eventually_gt_atTop b] with t ht hy
  have hx := neg_le.mp ht
  have h1 : EqOn f (fun _ => c) (Ioc (-t) a) := fun t h => ha t h.2
  have h2 : EqOn f (fun _ => d) (Ioc b t) := fun t h => hb t h.1
  have i1 := integrable_flat hx h1
  have i2 := integrable_flat hy.le h2
  refine ⟨i1.trans (hi.trans i2), ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 (hi.trans i2),
    ← intervalIntegral.integral_add_adjacent_intervals hi i2, integral_flat hx h1,
    integral_flat hy.le h2, ha _ hx, hb _ hy]
  ring

@[simp]
theorem pay_const (c : ℝ) : pay (fun _ => c) = 0 := by
  rw [pay_eq (a := 0) (b := 0) intervalIntegrable_const (fun _ _ => rfl) (fun _ _ => rfl)]
  simp

@[simp]
theorem pay_le_ite (a c : ℝ) : pay (fun t => if t ≤ a then c else 0) = a * c := by
  rw [pay_eq (a := a) (b := a) (c := c) (d := 0) IntervalIntegrable.refl
    (fun _ h => ite_eq_left h)
    (fun _ h => ite_eq_right h.not_ge)]
  simp

theorem OnGrid.pay_map {α : Type*} {s : Finset ℝ} {f : ℝ → α} (hf : OnGrid s f) (k : α → ℝ)
    : pay (fun t => k (f t)) = ∑ t ∈ s, t * (k (f t) - k (after f t)) := by
  obtain ⟨b, hb⟩ := hf.stepped.has_atTop
  rw [pay_congr (hf.expand hb k), pay_add, pay_const, zero_add, pay_sum]
  simp only [pay_le_ite]

theorem Stepped.ii (hf : Stepped f) : IntervalIntegrable f volume a b := by
  obtain ⟨c, hc⟩ := hf.has_atTop
  let g (t : ℝ) := (Iic t).indicator (fun _ => f t - after f t)
  have h : f = (fun _ => c) + ∑ t ∈ jumps f, g t := by
    funext x
    refine (hf.grid.expand hc id x).trans ?_
    simp only [id_eq, Pi.add_apply, Finset.sum_apply, g]
    refine congrArg (c + ·) (Finset.sum_congr rfl fun t _ => ?_)
    by_cases ht : x ≤ t <;> simp [ht]
  rw [h]
  refine intervalIntegrable_const.add (IntervalIntegrable.sum _ fun t _ => ?_)
  exact intervalIntegrable_iff.mpr (Integrable.indicator
    (intervalIntegrable_iff.mp intervalIntegrable_const) measurableSet_Iic)

theorem pay_compact
    (hi : ∀ a b, IntervalIntegrable f volume a b) (h₁ : ∀ᶠ t in atBot, f t = 0)
    (h₂ : ∀ᶠ t in atTop, f t = 0)
    : Integrable f ∧ pay f = ∫ t, f t := by
  obtain ⟨x, hx⟩ := eventually_atBot.mp h₁
  obtain ⟨y, hy⟩ := eventually_atTop.mp (h₂.and (eventually_ge_atTop x))
  have hxy := (hy y le_rfl).2
  have h (t : ℝ) (ht : t ∉ Ioc x y) : f t = 0 := by
    rcases le_or_gt t x with h | h
    · exact hx _ h
    · exact (hy t (le_of_not_ge (fun h' => ht ⟨h, h'⟩))).1
  constructor
  · have e : (Ioc x y).indicator f = f := by
      ext t
      by_cases ht : t ∈ Ioc x y <;> simp [ht, h]
    rw [← e]
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (hi x y).1
  · rw [pay_eq (hi x y) hx (fun t ht => (hy t ht.le).1), intervalIntegral.integral_of_le hxy,
      setIntegral_eq_integral_of_forall_compl_eq_zero h]
    ring

theorem pay_nonneg
    (hi : ∀ a b, IntervalIntegrable f volume a b) (h₁ : ∀ᶠ t in atBot, f t = 0)
    (h₂ : ∀ᶠ t in atTop, f t = 0) (h : ∀ t, 0 ≤ f t)
    : 0 ≤ pay f :=
  (integral_nonneg h).trans_eq (pay_compact hi h₁ h₂).2.symm

theorem pay_le
    (hf : ∀ a b, IntervalIntegrable f volume a b) (hg : ∀ a b, IntervalIntegrable g volume a b)
    (h₁ : ∀ᶠ t in atBot, f t = g t) (h₂ : ∀ᶠ t in atTop, f t = g t) (h : ∀ t, f t ≤ g t)
    : pay f ≤ pay g := by
  rw [← sub_nonneg, ← pay_sub]
  exact pay_nonneg
    (fun _ _ => (hg _ _).sub (hf _ _))
    (h₁.mono fun _ e => sub_eq_zero.mpr e.symm) (h₂.mono fun _ e => sub_eq_zero.mpr e.symm)
    (fun _ => sub_nonneg.mpr (h _))

theorem Stepped.pay_integral
    (hf : Stepped f) (h₁ : ∀ᶠ t in atBot, f t = 0) (h₂ : ∀ᶠ t in atTop, f t = 0)
    : pay f = ∫ t, f t :=
  (pay_compact (fun _ _ => hf.ii) h₁ h₂).2

theorem Stepped.pay_le
    (hf : Stepped f) (hg : Stepped g) (h₁ : ∀ᶠ t in atBot, f t = g t)
    (h₂ : ∀ᶠ t in atTop, f t = g t) (h : ∀ t, f t ≤ g t)
    : pay f ≤ pay g :=
  OAI.NumberTheory.BSD.RADCOM.C14.pay_le (fun _ _ => hf.ii) (fun _ _ => hg.ii) h₁ h₂ h

theorem Stepped.pay_shift
    (hf : Stepped f) (h₁ : ∀ᶠ t in atBot, f t = c) (h₂ : ∀ᶠ t in atTop, f t = d) (r : ℝ)
    : pay (fun t => f (t - r)) = pay f + r * (c - d) := by
  obtain ⟨x, hx⟩ := eventually_atBot.mp h₁
  obtain ⟨y, hy⟩ := eventually_atTop.mp h₂
  rw [pay_eq (a := x + r) (b := y + r) (c := c) (d := d) (hf.shift r).ii
      (fun _ h => hx _ (sub_le_iff_le_add.mpr h))
      (fun _ h => hy _ (le_sub_iff_add_le.mpr h.le)),
    intervalIntegral.integral_comp_sub_right, add_sub_cancel_right, add_sub_cancel_right,
    pay_eq (b := y) hf.ii hx (fun _ h => hy _ h.le)]
  ring

end
end OAI.NumberTheory.BSD.RADCOM.C14
