/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula

/-!
# From ramps to radial scores

The second difference with step `width` turns each ramp into a triangular
window. It sends the quadratic term of the elliptic ramp to a constant.
The remaining error has bounded first differences, so its contribution
to the Laplace transform stays bounded as the parameter tends to zero.
-/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW

open Window Real Set DirSeries
open OAI.NumberTheory.BSD.RADCOM (logPrime)
open OAI.NumberTheory.BSD.RADCOM.C09.Energy
  (Coarse ramps polar pairTrace cut transform transform_cut transform_summable)

variable (S : Set Nat.Primes)

public lemma match_powers {a : Nat.Primes → ℤ} {θ : Nat.Primes → ℝ} (i : PPIdx)
    (h : 2 * Real.sqrt i.1.val * Real.cos (θ i.1) = (a i.1 : ℝ)) :
    pairTrace a i.1 (ppow i) = 2 * Real.cos (ppAngle θ i) := by
  have pos : 0 < (i.1.val:ℝ) := by exact_mod_cast i.1.prop.pos
  have ht : (a i.1 : ℝ) / Real.sqrt i.1.val = 2 * Real.cos (θ i.1) := by
    rw [div_eq_iff (by positivity), ← h]
    ring
  unfold pairTrace ppAngle
  rw [ht]
  by_cases hi : i.2 <;> simp [ppow,hi,Real.cos_two_mul]
  ring

private def gain (h : ℝ) := 4 * (exp (h / 2) + exp (-h / 2) - 2)

private lemma moment_gain : tentMoment = gain width := by
  have h (a : ℝ) : boxR a * a = exp (a*width) - 1 := by
    have hd (x : ℝ) : HasDerivAt (fun t => exp (a*t)) (exp (a*x)*a) x :=
      by simpa using ((hasDerivAt_id' x).const_mul a).exp
    rw [boxR, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),mul_zero,exp_zero]
  have prod : exp (width/2) * exp (-width/2) = 1 := by
    rw [← exp_add,show width/2 + -width/2 = 0 by ring,exp_zero]
  rw [tentMoment_eq, momentR, gain,
    show boxR (1/2) = 2 * (exp (width/2) - 1) by
      rw [show width/2 = 1/2*width by ring, ← h]; ring,
    show boxR (-(1/2)) = 2 * (1 - exp (-width/2)) by
      have e := h (-(1/2)); rw [show -(1/2)*width = -width/2 by ring] at e; linarith]
  linear_combination -4 * prod

/-- Only the first two prime powers contribute to either sum. The support
starts beyond the width, so the reflected ramp adds no extra terms at zero. -/
private lemma kernel_eq_second_difference (T : Table) (b : Nat.Primes → ℕ → ℝ)
    (h : ∀ q : PP, q.p ∈ S → q.k ≤ 2 → T.a q = b q.p q.k)
    (x : ℝ) (hx : 0 ≤ x) :
    kernel S (fun i => T.a (inc i)) x =
      ramps S b (x+width) + ramps S b (x-width) - 2 * ramps S b x := by
  let A := cut S b
  have r (y : ℝ) : HasSum (fun q => A q * max (|y| - q.y) 0) (ramps S b y) :=
    (transform_cut S _ y) ▸ (transform_summable A |y|).hasSum
  refine (T.ker_sum S _ (fun _ _ => rfl) x).unique
    ((((r (x+width)).add (r (x-width))).sub ((r x).mul_left 2)).congr_fun (fun q => ?_))
  have hy : width < q.y := width_lt_half.trans_le ((half_le_logp q.p).trans
    (le_mul_of_one_le_left (logp_pos q.p).le (by exact_mod_cast q.k_pos)))
  have he : (T.lo S).ampl q = A q := by
    simp only [Table.ampl, Table.lo, A, cut, indicator, logp, logPrime]
    split
    · rename_i hq
      rw [h q hq.1 hq.2]
      ring
    · ring
  have ht : tent (x-q.y) =
      max (|x+width| - q.y) 0 + max (|x-width| - q.y) 0 - 2*max (|x|-q.y) 0 := by
    have hw := width_pos
    simp only [tent, abs_eq_max_neg, max_def]
    grind
  simp only [he, ht]
  ring

open MeasureTheory Filter
open scoped Topology

/-- A bounded first difference gives a uniformly bounded Laplace transform of
the second difference. Translating the exponential weight costs at most twice
the window width in L¹. -/
private lemma lap_step {g f : ℝ → ℝ} {c B : ℝ} (mg : Measurable g)
    (bg : ∀ x, ‖g x‖ ≤ B) (hz : ∀ x, 0 < x → f x + c = g x - g (x - width))
    {s : ℝ} (hs : 0 < s) : |lap f s + c / s| ≤ 2 * width * B := by
  let a := (Ioi (0:ℝ)).indicator fun x => exp (-s*x)
  let b := (Ioc (-width) 0).indicator fun _ => (2:ℝ)
  have ia : Integrable a := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
  have ib : Integrable b := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)
  have i : Integrable (fun x => a x - a (x+width)) := ia.sub (ia.comp_add_right width)
  have j := ia.mul_bdd mg.aestronglyMeasurable (.of_forall bg)
  have k : Integrable (fun x => a x * g (x-width)) :=
    ia.mul_bdd (mg.comp (by fun_prop : Measurable (fun x : ℝ => x-width))).aestronglyMeasurable
      (.of_forall fun x => bg _)
  have eq : lap f s + c / s = ∫ x, (a x - a (x+width)) * g x := by
    simp_rw [sub_mul]
    rw [integral_sub j (by simpa using k.comp_add_right width)]
    conv_rhs => rhs; rw [show (∫ x, a (x+width)*g x) = ∫ x, a x*g (x-width) by
      simpa using integral_add_right_eq_self (fun x => a x*g (x-width)) width]
    have aux : (∫ x, a x * c) = c / s := by
      rw [integral_mul_const]
      unfold a
      rw [integral_indicator measurableSet_Ioi, integral_exp_mul_Ioi (by linarith), mul_zero,
        exp_zero, neg_div_neg_eq]
      ring
    rw [← integral_sub j k, ← aux, ← eq_sub_iff_add_eq, ← integral_sub (j.sub' k) (ia.mul_const c),
      lap, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0 < x
    · simp only [a, indicator_of_mem (show x ∈ Ioi (0:ℝ) from h), ← mul_sub]
      rw [← hz x h, add_sub_cancel_right]
    simp [a,indicator,h]
  -- The shifted weight can exceed the original only on (-width, 0].
  have vary (x : ℝ) : |a x - a (x+width)| ≤ a x - a (x+width) + b x := by
    by_cases h : 0 < x
    · simp only [a,b,indicator,mem_Ioi,mem_Ioc,h,add_pos h width_pos,ite_true,
        h.not_ge,and_false,ite_false,add_zero]
      exact le_of_eq (abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
        (by nlinarith [width_pos]))))
    by_cases j : -width < x
    · have l : 0 < x + width := by linarith
      simp [a,b,h,l,j,le_of_not_gt h]
      linarith [exp_le_one_iff.mpr (show -(s * (x+width)) ≤ 0 by nlinarith)]
    simp [a,b,h,j,show ¬0 < x+width by linarith]
  rw [eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((i.add ib).mul_const B) (.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (vary x) (bg x) (norm_nonneg _) ((abs_nonneg _).trans (vary x))
  · simp only [Pi.add_apply]
    rw [integral_mul_const,integral_add i ib,integral_sub ia (ia.comp_add_right width),
      integral_add_right_eq_self,sub_self,zero_add]
    unfold b
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith [width_pos])]
    exact le_of_eq (by ring)

/-- A coarse bound on the ramp error controls both its second difference
and the Laplace transform after the constant term is removed. The same
estimate applies at `x` and at `x - width`, even when the latter is negative. -/
private lemma control_of_coarse {f e : ℝ → ℝ} {c : ℝ} (h : Coarse e) (m : Measurable e)
    (h₂ : ∀ x, 0 ≤ x → f x + c = e (x+width) + e (x-width) - 2 * e x) :
    boundedKernel f ∧ ∃ B : ℝ, 0 < B ∧ ∀ s, 0 < s → |lap f s + c / s| ≤ B := by
  obtain ⟨C, hC, h⟩ := h
  have w := width_pos
  let g (x : ℝ) := e (x + width) - e x
  have bg (x) : ‖g x‖ ≤ C * (1 + width) := by
    simpa only [g, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos w] using h (x+width) x
  have hz (x : ℝ) (hx : 0 ≤ x) : f x + c = g x - g (x - width) := by
    simp only [g, sub_add_cancel, h₂ x hx]
    ring
  refine ⟨⟨2 * C * (1 + width) + |c| + 1, by positivity, fun d hd => ?_⟩, ?_⟩
  · have := (norm_sub_le (g d) (g (d-width))).trans (add_le_add (bg d) (bg _))
    rw [← hz d hd, Real.norm_eq_abs] at this
    linarith [abs_sub (f d + c) c, show |f d + c - c| = |f d| by simp]
  · have mg : Measurable g :=
      (m.comp (by fun_prop : Measurable (fun x : ℝ => x+width))).sub m
    exact ⟨2 * width * (C * (1 + width)) + 1, by positivity, fun _ hs =>
      (lap_step mg bg (fun x hx => hz x hx.le) hs).trans (by linarith)⟩

/-- The scalar ramp estimate gives both bounds needed for the triangular window. -/
public theorem kernelFacts {S : Set Nat.Primes}
    (h : Coarse (fun x => ramps S (fun _ _ => 1) x - polar x)) : KernelFacts S := by
  obtain ⟨b,C,hC,k⟩ := control_of_coarse (f := Z S) (c := 0) h (by
    unfold ramps polar
    exact (Measurable.tsum fun _ => by fun_prop).sub (by fun_prop)) (by
    intro x hx
    have p : gain width * (exp (x/2) + exp (-x/2)) =
        polar (x+width) + polar (x-width) - 2*polar x := by
      simp only [gain,polar,sub_eq_add_neg,neg_add,neg_neg,add_div,exp_add]
      ring
    have e := kernel_eq_second_difference S Scalar.one (fun _ _ => 1) (fun _ _ _ => rfl) x hx
    change kernel S (fun _ => 1) x = _ at e
    rw [Z, e, moment_gain, p]
    unfold polar
    ring)
  refine ⟨b,C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using k s hs

/-- The remainder after subtracting `-c / s` is uniformly bounded, so
multiplying by `s` sends it to zero. This also covers `c = 0`. -/
private lemma scaled_lap_limit {f : ℝ → ℝ} {c C : ℝ}
    (bound : ∀ s, 0 < s → |lap f s + c / s| ≤ C) :
    Tendsto (fun s => s * lap f s) (𝓝[>] 0) (𝓝 (-c)) := by
  have atZero : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine (atZero.zero_mul_isBoundedUnder_le (g := fun s => lap f s + c / s)
    ⟨C, eventually_map.2 ?_⟩).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [Function.comp_apply, Real.norm_eq_abs] using bound s hs
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [mul_add, mul_div_cancel₀ _ (show 0 < s from hs).ne', sub_neg_eq_add]

/-- The quadratic term of the elliptic ramp bounds the radial score. -/
public theorem score_le_of_ramps {θ : Nat.Primes → ℝ} {tr : Nat.Primes → ℤ} {a r : ℕ}
    (ht : ∀ p ∈ S, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ))
    (h : Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2))
    (hr : RadialScores S θ r) : r ≤ a := by
  let T : Table := ⟨fun q => 2 * cos (q.k * θ q.p),fun q => by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)⟩
  have hb (q : PP) (hp : q.p ∈ S) (hq : q.k ≤ 2) : T.a q = pairTrace tr q.p q.k := by
    obtain ⟨i,rfl⟩ := inc_exists q hq
    exact (match_powers (θ := θ) (a := tr) i (ht _ hp)).symm
  obtain ⟨_, C, _, bound⟩ := control_of_coarse (f := K S θ) (c := a * width^2) h (by
    unfold ramps
    exact (Measurable.tsum fun _ => by fun_prop).add (by fun_prop)) (by
    intro x hx
    change kernel S (fun i => T.a (inc i)) x + _ = _
    rw [kernel_eq_second_difference S T _ hb x hx]
    ring)
  -- A score above a would force the same limit below -a * width².
  by_contra! lt
  obtain ⟨b, hab, hbr⟩ := exists_between (show (a : ℝ) < r by exact_mod_cast lt)
  have upper := le_of_tendsto (scaled_lap_limit bound) (hr.lap_K b hbr)
  linarith only [upper, mul_lt_mul_of_pos_right hab (pow_pos width_pos 2)]

end OAI.NumberTheory.RankCircuits.HW
