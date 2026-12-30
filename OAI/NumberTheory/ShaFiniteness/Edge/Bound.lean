/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Moment
public import OAI.NumberTheory.ShaFiniteness.Flags.Basic

/-!
# Exponential moment bounds on flag displacements via call prices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real

private lemma kernel (x d : ℝ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun s => exp s * max (x - (r*s+d)) 0) ∧
    ∫ s, exp s * max (x - (r*s+d)) 0 = (r * exp (-d/r)) * exp (r⁻¹*x) := by
  -- The change of variables t = u - s leaves the gamma density t * exp (-t) on t > 0.
  let u := -d / r + r⁻¹ * x
  let f := (Set.Ioi (0 : ℝ)).indicator (fun t => exp (-t) * t)
  have h1 : ∫ t, f t = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    have h := Gamma_nat_eq_factorial 1
    rw [Gamma_eq_integral (by norm_num)] at h
    simpa using h
  have e (t : ℝ) : exp (u - t) * max (x - (r * (u - t) + d)) 0 = (r * exp u) * f t := by
    have payoff : x - (r * (u - t) + d) = r * t := by
      unfold u
      field_simp
      ring
    have density : f t = exp (-t) * max t 0 := by
      simp only [f, Set.indicator, Set.mem_Ioi, max_def, mul_ite, mul_zero, ← not_le, ite_not]
    rw [payoff, density, mul_comm r (exp u), mul_mul_mul_comm, ← exp_add, ← sub_eq_add_neg,
      mul_max_of_nonneg _ _ hr.le, mul_zero]
  rw [← integrable_comp_sub_left _ u, ← integral_sub_left_eq_self _ volume u]
  simp_rw [e]
  refine ⟨(integrable_of_integral_eq_one h1).const_mul _, ?_⟩
  rw [integral_const_mul, h1, mul_one, mul_assoc, ← exp_add]

/--
Exponential moment bound. The exponent on the displacement is `r⁻¹` and
we allow a displacement budget `d`. Thus `r=d=1` gives mgf bound `exp 1`.
-/
structure Bnd {X : Type*} [WBT X] (x y : X) (r d : ℝ) : Prop where
  pos : 0 < r
  moment : Moment (displ x y) r⁻¹ (d / r)

variable {X : Type*} [WBT X] {x y z : X} {r d : ℝ}

def tent (x y : X) (r d s : ℝ) : ℝ := exp s * call x y (r * s + d)

lemma tent_meas (x y : X) (r d : ℝ) : Measurable (tent x y r d) :=
  (continuous_exp.mul (continuous_call.comp (show Continuous
    (fun s => (x,y,r*s+d)) by fun_prop))).measurable

lemma tent_nonneg (x y : X) (r d s : ℝ) : 0 ≤ tent x y r d s :=
  mul_nonneg (exp_pos _).le (call_nonneg ..)

namespace Bnd

lemma weaken (h : Bnd x y r d) {a} (ha : d ≤ a) : Bnd x y r a :=
  ⟨h.pos, h.moment.weaken (div_le_div_of_nonneg_right ha h.pos.le)⟩

lemma tent_iff (hr : 0 < r) (a) :
    Bnd x y r d ↔ Bill volume (tent x y r a) (r * exp ((d-a)/r)) := by
  have e : tent x y r a = fun s => ∫ t, exp s * max (t - (r*s+a)) 0 ∂displ x y := by
    funext s
    rw [tent, integral_const_mul, ← displ_call, strike]
  rw [e, ← Bill.swap_iff (fun t s => exp s * max (t - (r*s+a)) 0)
    (by unfold Function.uncurry; fun_prop) (by intros; positivity)
    (fun t => (kernel t a hr).1)
    (fun s => (Strike.payoff (displ_int x y) (r * s + a)).const_mul (exp s))]
  simp only [(kernel _ _ hr).2]
  rw [show (d-a)/r = -a/r + d/r by ring, exp_add, ← mul_assoc, Bill.scale_iff (by positivity)]
  exact ⟨(·.moment), (fun h => ⟨hr,h⟩)⟩

lemma bill_iff (hr : 0 < r) : Bnd x y r d ↔ Bill volume (tent x y r d) r := by
  simpa using tent_iff (x := x) (y := y) (d := d) hr d

lemma bill (h : Bnd x y r d) : Bill volume (tent x y r d) r :=
  (bill_iff h.pos).mp h

/-- Exponential triangle inequality, adding temperature and budget. -/
lemma trans {s a} (h : Bnd x y r d) (k : Bnd y z s a) : Bnd x z (r+s) (d+a) := by
  refine (bill_iff (add_pos h.pos k.pos)).mpr
    ((h.bill.add k.bill).mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, tent, ← mul_add, show (r+s)*u+(d+a) = (r*u+d)+(s*u+a) by ring]
  exact mul_le_mul_of_nonneg_left (call_triangle ..) (exp_pos _).le

lemma mono_left (h : Bnd x y r d) (hle : x ≤ z) : Bnd z y r d := by
  refine (bill_iff h.pos).mpr (h.bill.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  rw [tent, tent, call_left, call_left]
  exact mul_le_mul_of_nonneg_left (gap_anti_right _ hle) (exp_pos _).le

private lemma union_call {ι : Type*} (x : X) (y : ι → X) {s : Finset ι} (hs : s.Nonempty)
    (t : ℝ) : call x (s.sup' hs y) t ≤ ∑ i ∈ s, call x (y i) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons]
    refine le_trans ?_ (add_le_add le_rfl ih)
    simpa only [call, sup_idem] using gap_sup_le (y a) (s.sup' hs y) (shift x t) (shift x t)

/-- Exponential union bound for joins; no classicality of the family needed. -/
lemma union {ι : Type*} [Fintype ι] [Nonempty ι] {y : ι → X} (h : ∀ i, Bnd x (y i) r d) :
    Bnd x (Finset.univ.sup' Finset.univ_nonempty y) r (d + r * log (Nat.card ι)) := by
  have hr := (h (Classical.arbitrary ι)).pos
  rw [tent_iff hr d, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne',
    Nat.card_eq_fintype_card, exp_log (by positivity)]
  have k := Bill.sum (fun i => (h i).bill)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at k
  refine k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_
  simp only [tent, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (union_call ..) (exp_pos _).le

lemma of_le (hn : rate X = 1) (hr : 0 < r) (h : y ≤ shift x d) : Bnd x y r d := by
  have cap : Bill (displ x y) (fun _ => exp (d / r)) (exp (d / r)) := by
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, displ_mass, hn, one_smul]
  refine ⟨hr, cap.mono_ae (by fun_prop) (.of_forall fun _ => (exp_pos _).le) ?_⟩
  filter_upwards [displ_le h] with t ht
  rw [exp_le_exp, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr hr).le

lemma self (hn : rate X = 1) (hr : 0 < r) (x : X) : Bnd x x r 0 :=
  of_le hn hr (by rw [shift_zero])

end Bnd
end OAI.NumberTheory.ShaFiniteness.Edge
