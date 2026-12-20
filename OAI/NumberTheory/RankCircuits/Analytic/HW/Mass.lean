/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Zeta
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula

/-! The triangular window is the second difference of the scalar ramp. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW

open Window Real Set
open OAI.NumberTheory.BSD.RADCOM (logPrime)
open OAI.NumberTheory.BSD.RADCOM.C09.Energy (Coarse ramps polar pairTrace)

variable (S : Set Nat.Primes)

private def primes (a : ℝ) := ((finite_logp_le a).subset
    (show {p : Nat.Primes | p ∈ S ∧ logp p ≤ a} ⊆ _ from fun _ h => h.2)).toFinset

private def box (a : ℝ) : Finset PPIdx := primes S a ×ˢ Finset.univ

private lemma in_box {q : PPIdx} {a : ℝ} : q ∈ box S a ↔ q.1 ∈ S ∧ logp q.1 ≤ a := by
  simp [box, primes]

private lemma ramp_sum (c : Nat.Primes → ℕ → ℝ) {a x : ℝ} (hx : |x| ≤ a) :
    ramps S c x = ∑ q ∈ box S a, weight q * c q.1 (ppow q) * max (|x|-shift q) 0 := by
  classical
  let f (p : Nat.Primes) := ∑ b : Bool, weight (p,b) * c p (ppow (p,b)) * max (|x|-shift (p,b)) 0
  have e : ramps S c x = ∑' p : S, f p := by
    refine tsum_congr fun p => ?_
    rw [show Finset.Icc (1:ℕ) 2 = {1,2} by decide]
    simp [f, weight, shift, ppow, logp, logPrime, add_comm]
  rw [e,tsum_subtype S f,tsum_eq_sum (s := primes S a),box,Finset.sum_product]
  · exact Finset.sum_congr rfl fun p hp =>
      indicator_of_mem (show p ∈ S from ((Set.Finite.mem_toFinset _).mp hp).1) f
  intro p hp
  by_cases hs : p ∈ S
  · rw [indicator_of_mem hs]
    have hl : a < logp p := lt_of_not_ge fun h => hp ((Set.Finite.mem_toFinset _).mpr ⟨hs,h⟩)
    exact Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (max_eq_right
      (sub_nonpos.mpr ((hx.trans hl.le).trans (logp_le_shift (p,b)))))
  exact indicator_of_notMem hs _

private lemma triangle (x h a : ℝ) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    max (|x+h|-a) 0 + max (|x-h|-a) 0 - 2 * max (|x|-a) 0 =
      max (h-|x-a|) 0 + max (h-|x+a|) 0 := by
  have reflect (y : ℝ) : max (|y|-a) 0 = max (y-a) 0 + max (-y-a) 0 := by
    simp only [abs_eq_max_neg, max_def]; grind
  have step (y : ℝ) : max (y+h) 0 + max (y-h) 0 - 2 * max y 0 = max (h-|y|) 0 := by
    simp only [abs_eq_max_neg, max_def]; grind
  simp_rw [reflect]
  rw [show |x+a| = |-x-a| by rw [← neg_add', abs_neg], ← step, ← step]
  simp only [show x+h-a = x-a+h by ring,show x-h-a = x-a-h by ring,
    show -(x+h)-a = -x-a-h by ring,show -(x-h)-a = -x-a+h by ring]
  ring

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

public lemma tent_kernel {tr : Nat.Primes → ℤ} (x : ℝ) (hx : 0 ≤ x) {θ : Nat.Primes → ℝ}
    (ht : ∀ p ∈ S, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ)) :
    let F := ramps S (pairTrace tr)
    F (x+width) + F (x-width) - 2 * F x = K S θ x := by
  have hh := width_pos.le
  unfold K
  dsimp only
  rw [kernel_eq_sum _ _ _ (box S (|x|+width)) (fun q h => ((in_box S).mp h).1)]
  · rw [ramp_sum S _ ((abs_add_le x width).trans (by rw [abs_of_nonneg hh])),
      ramp_sum S _ ((abs_sub x width).trans (by rw [abs_of_nonneg hh])),
      ramp_sum S _ (le_add_of_nonneg_right hh), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have ht' := match_powers q (ht q.1 ((in_box S).mp hq).1)
    rw [← ht']
    have t := triangle x width (shift q) hh (hh.trans (width_lt_shift _).le)
    rw [abs_of_pos (show 0 < x+shift q by linarith [width_pos,width_lt_shift q]),
      max_eq_right (show width - (x+shift q) ≤ 0 by linarith [width_lt_shift q]),add_zero] at t
    rw [tent, ← t]
    ring
  intro q hq h
  exact (in_box S).mpr ⟨hq,(logp_le_shift q).trans (by linarith [(abs_lt.mp h).1,le_abs_self x])⟩

private def delta (x h : ℝ) := ∑ q ∈ box S (|x|+h), weight q *
  (max (h-|x-shift q|) 0 + max (h-|x+shift q|) 0)

private def gain (h : ℝ) := 4 * (exp (h/2) + exp (-h/2) - 2)

private def err (x : ℝ) := ramps S (fun _ _ => 1) x - polar x

private lemma delta_eq (x h : ℝ) (hh : 0 ≤ h) :
    delta S x h - gain h * (exp (x/2) + exp (-x/2)) =
      (err S (x+h) - err S x) + (err S (x-h) - err S x) := by
  have e : delta S x h = ramps S (fun _ _ => 1) (x+h) + ramps S (fun _ _ => 1) (x-h)
      - 2 * ramps S (fun _ _ => 1) x := by
    rw [delta, ramp_sum S (fun _ _ => 1) ((abs_add_le x h).trans (by rw [abs_of_nonneg hh])),
      ramp_sum S (fun _ _ => 1) ((abs_sub x h).trans (by rw [abs_of_nonneg hh])),
      ramp_sum S (fun _ _ => 1) (le_add_of_nonneg_right hh), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← triangle _ _ _ hh (width_pos.le.trans (width_lt_shift _).le)]
    ring
  have p : gain h * (exp (x/2) + exp (-x/2)) = polar (x+h) + polar (x-h) - 2*polar x := by
    simp only [gain,polar,sub_eq_add_neg,neg_add,neg_neg,add_div,exp_add]
    ring
  rw [e,p]; unfold err; ring

private lemma difference {C : ℝ} (hC : ∀ x y : ℝ,
    |(ramps S (fun _ _ => 1) x - polar x) - (ramps S (fun _ _ => 1) y - polar y)| ≤
      C * (1 + |x-y|)) (x h : ℝ) (hh : 0 ≤ h) :
    |delta S x h - gain h * (exp (x/2) + exp (-x/2))| ≤ 2*C*(1+h) := by
  have u := hC (x+h) x
  have v := hC (x-h) x
  rw [add_sub_cancel_left,abs_of_nonneg hh] at u
  rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hh] at v
  rw [delta_eq S x h hh]; unfold err
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp u).1,(abs_le.mp u).2,
    (abs_le.mp v).1,(abs_le.mp v).2])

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

private lemma at_width (x : ℝ) (hx : 0 ≤ x) : delta S x width = kernel S (fun _ => 1) x := by
  rw [kernel_eq_sum _ _ _ (box S (|x|+width)) (fun q h => ((in_box S).mp h).1)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [abs_of_pos (show 0 < x+shift q by linarith [width_pos,width_lt_shift q]),
      max_eq_right (show width - (x+shift q) ≤ 0 by linarith [width_lt_shift q]),add_zero,mul_one]
    rfl
  intro q hq h
  exact (in_box S).mpr ⟨hq,(logp_le_shift q).trans (by linarith [(abs_lt.mp h).1,le_abs_self x])⟩

private lemma patch_le (x : ℝ) : ∑ q ∈ patch S x, weight q ≤ delta S x 2 := by
  have sub : patch S x ⊆ box S (|x|+2) := by
    intro q h
    obtain ⟨hq,h⟩ := (mem_patch S).mp h
    exact (in_box S).mpr ⟨hq,(logp_le_shift q).trans (by linarith [(abs_le.mp h).1,le_abs_self x])⟩
  unfold delta
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
    mul_nonneg (weight_pos q).le (add_nonneg (le_max_right ..) (le_max_right ..)))
  refine Finset.sum_le_sum fun q h => le_mul_of_one_le_right (weight_pos q).le ?_
  exact le_add_of_le_of_nonneg (le_max_of_le_left (by linarith [((mem_patch S).mp h).2]))
    (le_max_right ..)

open MeasureTheory Filter

/-- A bounded first difference gives a uniformly bounded Laplace transform of
the second difference. Translating the exponential weight costs at most twice
the window width in L¹. -/
private lemma lap_step {g : ℝ → ℝ} {B : ℝ} (mg : Measurable g)
    (bg : ∀ x, ‖g x‖ ≤ B) (hz : ∀ x, 0 < x → Z S x = g x - g (x-width))
    {s : ℝ} (hs : 0 < s) : |lap (Z S) s| ≤ 2 * width * B := by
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
  have eq : lap (Z S) s = ∫ x, (a x - a (x+width)) * g x := by
    simp_rw [sub_mul]
    rw [integral_sub j (by simpa using k.comp_add_right width)]
    conv_rhs => rhs; rw [show (∫ x, a (x+width)*g x) = ∫ x, a x*g (x-width) by
      simpa using integral_add_right_eq_self (fun x => a x*g (x-width)) width]
    rw [← integral_sub j k,lap,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0 < x
    · simp [a,indicator,h,hz x h,mul_sub]
    simp [a,indicator,h]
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

private theorem scalar_bounds (h : Coarse (err S)) : KernelFacts S := by
  obtain ⟨C,hC,h⟩ := h
  have w := width_pos
  refine ⟨?_,?_,?_⟩
  · refine ⟨1 + (6*C + 2*|gain 2|) * exp 1, by positivity, fun d => ?_⟩
    by_cases hd : -1 ≤ d
    · have e : 1 ≤ exp 1 * exp (d/2) := by rw [← exp_add]; exact one_le_exp_iff.mpr (by linarith)
      have b : exp (d/2) + exp (-d/2) ≤ 2 * (exp 1 * exp (d/2)) := by
        rw [← exp_add,two_mul]
        exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))
      refine (patch_le S d).trans ?_
      have m := mul_le_mul (le_abs_self (gain 2)) b (by positivity) (abs_nonneg _)
      nlinarith only [m, (abs_le.mp (difference S h d 2 (by norm_num))).2,
        mul_le_mul_of_nonneg_left e hC, exp_pos (d/2)]
    · refine le_trans (Finset.sum_nonpos fun q hq => ?_) (by positivity)
      exact False.elim (by linarith [(abs_le.mp ((mem_patch S).mp hq).2).1,
        width_pos, width_lt_shift q])
  · refine ⟨2*C*(1+width)+1,0,by positivity,fun d hd => ?_⟩
    rw [Z, ← at_width S d hd, moment_gain,pow_zero,mul_one]
    exact (difference S h d width width_pos.le).trans (by linarith)
  · let g (x : ℝ) := err S (x+width) - err S x
    have mg : Measurable g := by
      have m : Measurable (err S) := by
        unfold err ramps
        exact (Measurable.tsum fun _ => by fun_prop).sub (by unfold polar; fun_prop)
      exact (m.comp (by fun_prop : Measurable (fun x : ℝ => x+width))).sub m
    have bg (x) : ‖g x‖ ≤ C*(1+width) := by
      simpa only [g,Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos w] using h (x+width) x
    refine ⟨2*width*(C*(1+width))+1,by positivity,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine le_trans (lap_step S mg bg ?_ hs) (by linarith)
    intro x hx
    rw [Z, ← at_width S x hx.le, moment_gain, delta_eq S _ _ w.le]
    simp only [g,sub_add_cancel]
    ring

public theorem kernelFacts (rh : Zeta.RH ℚ) {S : Set Nat.Primes} (hS : Sᶜ.Finite) : KernelFacts S :=
  scalar_bounds S (OAI.NumberTheory.BSD.RADCOM.C09.Energy.Scalar.bound rh S hS)

end OAI.NumberTheory.RankCircuits.HW
