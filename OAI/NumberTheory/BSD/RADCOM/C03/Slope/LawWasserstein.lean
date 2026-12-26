/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Continuity of convolution and dilation

The call of a product is the integral of calls of one factor against the other. When a law
converges, its calls converge uniformly, up to an error growing linearly in the strike.
Finite first moments control the integral of that error, in either factor.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

variable {ι : Type*} {l : Filter ι} {f : ι → SLaw}

/-- Near `b`, calls are close to those of `b` at all strikes, relative to `1 + |s|`. -/
lemma eventually_call_near (b : SLaw) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 b, ∀ s, |c.call s - b.call s| ≤ ε * (1 + |s|) := by
  have hε' : 0 < ε / 2 := half_pos hε
  -- Beyond some `T`, the calls to the right and the puts to the left are small.
  obtain ⟨T, hc, hp⟩ := ((b.call_tail.eventually (eventually_lt_nhds hε')).and
    (b.put_neg_tail.eventually (eventually_lt_nhds hε'))).exists
  -- In between, use compactness.
  have hmid : ∀ᶠ c in 𝓝 b, ∀ s ∈ Icc (-T) T, |c.call s - b.call s| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have hcont : Continuous fun z : SLaw × ℝ ↦ |z.1.call z.2 - b.call z.2| :=
      ((continuous_call₂ continuous_fst continuous_snd).sub
        (b.call_continuous.comp continuous_snd)).abs
    exact (hcont.tendsto (b, s)).eventually (eventually_lt_nhds (by simpa using hε))
  have hid : Tendsto (fun c : SLaw ↦ c) (𝓝 b) (𝓝 b) := tendsto_id
  have hmass := (hid.slMass.sub_const b.mass).abs
  have hmoment := (hid.slMoment.sub_const b.moment).abs
  rw [sub_self, abs_zero] at hmass hmoment
  filter_upwards [hmid, (hid.slCall T).eventually (eventually_lt_nhds hc),
    (hid.slPut (-T)).eventually (eventually_lt_nhds hp),
    hmass.eventually (eventually_lt_nhds hε), hmoment.eventually (eventually_lt_nhds hε')]
    with c hmid hcT hpT hm hM s
  have hs := mul_nonneg hε.le (abs_nonneg s)
  rcases le_total T s with hTs | hsT
  · have h₁ := (c.call_antitone hTs).trans_lt hcT
    have h₂ := (b.call_antitone hTs).trans_lt hc
    rw [abs_le]
    constructor <;> linarith [c.call_nonneg s, b.call_nonneg s]
  rcases le_total (-T) s with hs' | hs'
  · exact (hmid s ⟨hs', hsT⟩).le.trans (by linarith)
  · -- By parity a call to the left is a put, plus a term from the mass and moment.
    have h₁ := (c.put_monotone hs').trans_lt hpT
    have h₂ := (b.put_monotone hs').trans_lt hp
    have hput : |c.put s - b.put s| ≤ ε / 2 := by
      rw [abs_le]
      constructor <;> linarith [c.put_nonneg s, b.put_nonneg s]
    have hsmall : |(c.mass - b.mass) * s| ≤ ε * |s| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hm.le (abs_nonneg s)
    have hsplit : c.call s - b.call s =
        (c.put s - b.put s) + (c.moment - b.moment) - (c.mass - b.mass) * s := by
      linarith [c.parity s, b.parity s]
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith

/-- Closeness of calls survives convolution with a third law. -/
lemma call_mul_near {b c : SLaw} {ε : ℝ} (h : ∀ s, |c.call s - b.call s| ≤ ε * (1 + |s|))
    (a : SLaw) (t : ℝ) :
    |(a * c).call t - (a * b).call t| ≤ ε * (a.mass + a.dev t) := by
  have hone : a.mass = ∫ _, (1 : ℝ) ∂a.μ := by simp [mass]
  rw [call_mul, call_mul, ← integral_sub (a.call_mul_int c t) (a.call_mul_int b t), hone, dev,
    ← integral_add (integrable_const _) (a.dev_int t), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((a.call_mul_int c t).sub (a.call_mul_int b t)).abs
    (((integrable_const _).add (a.dev_int t)).const_mul ε) fun x ↦ ?_)
  simpa only [abs_sub_comm t x] using h (t - x)

/-- Replace the two factors one at a time. -/
lemma tendsto_call_mul (a b : SLaw) (t : ℝ) :
    Tendsto (fun p : SLaw × SLaw ↦ (p.1 * p.2).call t) (𝓝 (a, b)) (𝓝 ((a * b).call t)) := by
  let R (p : SLaw × SLaw) : ℝ := p.1.mass + p.1.dev t + (b.mass + b.dev t)
  have hfst : Tendsto (fun p : SLaw × SLaw ↦ p.1) (𝓝 (a, b)) (𝓝 a) := continuous_fst.tendsto _
  have hsnd : Tendsto (fun p : SLaw × SLaw ↦ p.2) (𝓝 (a, b)) (𝓝 b) := continuous_snd.tendsto _
  have hR : Tendsto R (𝓝 (a, b)) (𝓝 (R (a, b))) :=
    (hfst.slMass.add (hfst.slDev t)).add tendsto_const_nhds
  have hR0 : 0 ≤ R (a, b) := add_nonneg (add_nonneg a.mass_nonneg (a.dev_nonneg t))
    (add_nonneg b.mass_nonneg (b.dev_nonneg t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hR1 : 0 < R (a, b) + 1 := add_pos_of_nonneg_of_pos hR0 one_pos
  let δ := ε / (R (a, b) + 1)
  have hδ : 0 < δ := div_pos hε hR1
  filter_upwards [hfst.eventually (a.eventually_call_near hδ),
    hsnd.eventually (b.eventually_call_near hδ),
    hR.eventually (eventually_lt_nhds (lt_add_one _))] with p ha hb hp
  have h₁ := call_mul_near hb p.1 t
  have h₂ := call_mul_near ha b t
  rw [mul_comm b, mul_comm b] at h₂
  calc
    dist ((p.1 * p.2).call t) ((a * b).call t)
      ≤ |(p.1 * p.2).call t - (p.1 * b).call t| + |(p.1 * b).call t - (a * b).call t| :=
        abs_sub_le _ _ _
    _ ≤ δ * R p := (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm
    _ < δ * (R (a, b) + 1) := mul_lt_mul_of_pos_left hp hδ
    _ = ε := div_mul_cancel₀ _ hR1.ne'

variable {a b}

lemma tendsto_mul (h : Tendsto f l (𝓝 a)) {g : ι → SLaw} (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply tendsto_of_call
  · simpa only [mass_mul] using h.slMass.mul k.slMass
  · simpa only [moment_mul] using (h.slMoment.mul k.slMass).add (h.slMass.mul k.slMoment)
  · exact fun t ↦ (tendsto_call_mul a b t).comp (h.prodMk_nhds k)

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

private lemma tendsto_dilate_pos (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  apply tendsto_of_call
  · simpa using h.slMass
  · simpa using hg.mul h.slMoment
  intro t
  have e : (a.dilate c).call t = c * a.call (t / c) := by
    rw [← call_dilate _ hc.le, mul_div_cancel₀ _ hc.ne']
  rw [e]
  refine (hg.mul (h.slCall₂ (tendsto_const_nhds.div hg hc.ne'))).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_nhds hc)] with i hi
  rw [← call_dilate _ hi.le, Pi.div_apply, mul_div_cancel₀ _ hi.ne']

@[simp] lemma dilate_zero (a : SLaw) : a.dilate 0 = (dirac 0).scale a.mass := by
  have hd : (a.dilate 0).dev 0 = 0 := by simpa using a.dev_dilate 0 0
  rw [dev_eq_zero] at hd
  simpa using eq_dirac hd.2 hd.1

lemma _root_.Filter.Tendsto.slDilate (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact tendsto_dilate_pos h hg hc
  · subst c
    rw [dilate_zero]
    apply tendsto_dirac_scale a.mass_nonneg
    · simpa only [mass_dilate] using h.slMass
    · have hd (a : SLaw) (c : ℝ) : (a.dilate c).dev 0 = |c| * a.dev 0 := by
        simpa only [mul_zero] using a.dev_dilate c 0
      simpa only [hd, abs_zero, zero_mul] using hg.abs.mul (h.slDev 0)
  · have hd := tendsto_dilate_pos h hg.neg (neg_pos.mpr hc)
    simpa only [Function.comp_def, dilate_neg, reflect_reflect]
      using (continuous_reflect.tendsto _).comp hd

end OAI.NumberTheory.BSD.RADCOM.SLaw
