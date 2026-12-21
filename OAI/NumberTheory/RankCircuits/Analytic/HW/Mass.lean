/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Scalar
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Formula

/-!
# From ramps to first differences

The second difference with step `width` turns each ramp into a triangular
window. It sends the quadratic term of the elliptic ramp to a constant.
The remaining error has bounded first differences, so we can average its
second differences over a finite grid by telescoping.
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

private lemma control_of_coarse {f e : ℝ → ℝ} {c : ℝ} (h : Coarse e)
    (h₂ : ∀ x, 0 ≤ x → f x + c = e (x+width) + e (x-width) - 2 * e x) :
    Difference f c := by
  obtain ⟨C,hC,h⟩ := h
  have w := width_pos
  refine ⟨fun x => e x - e (x-width), C*(1+width), by positivity, fun x _ => ?_, fun x hx => ?_⟩
  · simpa only [sub_sub_cancel, abs_of_pos w] using h x (x-width)
  · simp only [h₂ x hx, add_sub_cancel_right]
    ring

/-- The scalar kernel has no constant term. -/
public theorem kernelFacts {S : Set Nat.Primes}
    (h : Coarse (fun x => ramps S (fun _ _ => 1) x - polar x)) : Difference (Z S) 0 := by
  refine control_of_coarse h ?_
  intro x hx
  have p : gain width * (exp (x/2) + exp (-x/2)) =
      polar (x+width) + polar (x-width) - 2*polar x := by
    simp only [gain,polar,sub_eq_add_neg,neg_add,neg_neg,add_div,exp_add]
    ring
  have e := kernel_eq_second_difference S Scalar.one (fun _ _ => 1) (fun _ _ _ => rfl) x hx
  change kernel S (fun _ => 1) x = _ at e
  rw [Z, e, moment_gain, p]
  unfold polar
  ring

/-- The quadratic term leaves a constant of size a times the squared width. -/
public theorem elliptic_difference {θ : Nat.Primes → ℝ} {tr : Nat.Primes → ℤ} {a : ℕ}
    (ht : ∀ p ∈ S, 2 * Real.sqrt p.val * Real.cos (θ p) = (tr p : ℝ))
    (h : Coarse (fun x => ramps S (pairTrace tr) x + a * x^2 / 2)) :
    Difference (K S θ) (a * width^2) := by
  let T : Table := ⟨fun q => 2 * cos (q.k * θ q.p),fun q => by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)⟩
  have hb (q : PP) (hp : q.p ∈ S) (hq : q.k ≤ 2) : T.a q = pairTrace tr q.p q.k := by
    obtain ⟨i,rfl⟩ := inc_exists q hq
    exact (match_powers (θ := θ) (a := tr) i (ht _ hp)).symm
  refine control_of_coarse h ?_
  intro x hx
  change kernel S (fun i => T.a (inc i)) x + _ = _
  rw [kernel_eq_second_difference S T _ hb x hx]
  ring

end OAI.NumberTheory.RankCircuits.HW
