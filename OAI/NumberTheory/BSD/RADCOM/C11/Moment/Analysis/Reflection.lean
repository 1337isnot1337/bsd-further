/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law
import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α] {T : Trial v α}

/-- Total feedback rate after paying both probes. -/
def rate (T : Trial v α) :=
  2 * (T.η / (1 + T.η))

namespace Valid
variable (h : T.Valid)

/-- Law push of an integrable trial score. -/
def lawOf (h : T.Valid) {f : α → ℝ} (hf : Integrable f T.ν) : SLaw where
  μ := T.ν.map f
  finite := have := h.finite; inferInstance
  integrable := (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr hf

private lemma callOf {f : α → ℝ} (hf : Integrable f T.ν) (t) :
    (h.lawOf hf).call t = ∫ x, (f x - t)⁺ ∂T.ν :=
  integral_map hf.aemeasurable (by fun_prop)

private lemma sqOf {f : α → ℝ} (hf : Integrable f T.ν) :
    (h.lawOf hf).Square ↔ MemLp f 2 T.ν := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact integrable_map_measure (by fun_prop) hf.aemeasurable

include h in
theorem int (Y : Form v) : Integrable (fun x => Y.dot (T.s x)) T.ν :=
  Y.dot.toContinuousLinearMap.integrable_comp h.integrable

/-- Score law at a test. -/
def law (Y : Form v) := h.lawOf (h.int Y)

theorem law_square (Y) : (h.law Y).Square ↔ MemLp (fun x => Y.dot (T.s x)) 2 T.ν := h.sqOf _

private lemma law_call (Y t) : (h.law Y).call t = T.call Y t :=
  h.callOf _ _

private lemma parity (Y t) :
    T.call Y t - (h.law Y).put t = T.μ Y - T.rank * t := by
  have hmass : (h.law Y).mass = T.rank :=
    congrArg ENNReal.toReal (Measure.map_apply_of_aemeasurable (h.int Y).aemeasurable MeasurableSet.univ)
  have hm : (h.law Y).moment = T.μ Y :=
    integral_map (h.int Y).aemeasurable (by fun_prop)
  rw [← h.law_call, SLaw.parity, hm, hmass]

/-- Auxiliary finite-energy law from the two given one-sided bounds. -/
def reserve : SLaw := h.lawOf ((h.int T.a).pos_part) + h.lawOf ((h.int T.b).neg.pos_part)

private lemma square_reserve : h.reserve.Square :=
  ((h.sqOf _).mpr h.l2a).add ((h.sqOf _).mpr h.l2b)

private lemma reserve_pays (t : ℝ) (ht : 0 ≤ t) :
    (h.law T.a).call t + (h.law T.b).put (-t) ≤ h.reserve.fee t := by
  have hb : (h.law T.b).put (-t) = ∫ x, (-t - T.b.dot (T.s x))⁺ ∂T.ν :=
    integral_map (h.int _).aemeasurable (by fun_prop)
  have hf (r : ℝ) : (r-t)⁺ = (max r 0 - t)⁺ := by
    simp [posPart, sup_sub, max_assoc, ht]
  refine le_trans ?_ (le_add_of_nonneg_right (h.reserve.put_nonneg _))
  rw [hb, law_call, reserve, SLaw.call_add, callOf, callOf, Trial.call]
  apply le_of_eq
  congr 1
  · exact integral_congr_ae (.of_forall fun _ => hf _)
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp
    rw [neg_sub_comm]
    exact hf _

def budget (E : Euler v) :=
  (1 - T.η)⁻¹ * (h.reserve.ms / 2) - T.η / (1 + T.η) * (E T.p.sq T.q.sq + E T.q.sq T.p.sq)

end Valid

/-- Fixed-scale limit degree and payments. -/
structure Site (T : Trial v α) (E : Euler v) {L : Type*} [RankLat L] (D : Deg L (Form v)) (R : ℝ)
    : Prop where
  growth : D.EGrowth
  mass : total L = T.rank
  top : D.deg ⊤ = 0
  fixed : T.Fixed R D
  scale : 0 ≤ R
  /-- Uncharged payments from the energy inequality. -/
  pay_p : (D.test T.p.sq).s + E T.p.sq T.q.sq ≤ (D.test T.a).s
  pay_q : (D.test T.q.sq).s + E T.q.sq T.p.sq ≤ (D.test T.a).s

namespace Site
variable
  {L : Type*} [RankLat L]
  {D : Deg L (Form v)} {R : ℝ} {E : Euler v} (g : Site T E D R)
  (h : T.Valid)

include g

private lemma colen (w : L) : 0 ≤ T.rank - len w := by
  rw [← g.mass]
  exact sub_nonneg.mpr (len_mono le_top)

private lemma call_le {Y : Form v} (hy : 0 ≤ Y) {t c : ℝ} :
    (D.test Y).slope.call t ≤ c ↔ ∀ x, D.Reg x → Y.dot (D.deg x) - t * len x ≤ c := by
  have fin := g.growth.test hy
  rw [fin.slope_call]
  exact fin.feasible.H_le_iff

private lemma put_le {Y : Form v} (hy : 0 ≤ Y) {t c : ℝ} :
    (D.test Y).slope.put (-t) ≤ c ↔
      ∀ x, D.Reg x → Y.dot (D.deg x) - t * (T.rank - len x) ≤ c := by
  have fin := g.growth.test hy
  rw [fin.slope_put, Deg.put, sub_le_iff_le_add, fin.feasible.H_le_iff]
  simp only [Deg.score, Deg.deg_test, g.top, map_zero, ← g.mass, total,
    neg_mul, sub_neg_eq_add, zero_add, Deg.reg_test, mul_sub,
    sub_sub_eq_add_sub, sub_le_iff_le_add]

private lemma call {t : ℝ} (lo : -R ≤ t) (hi : t ≤ R) :
    (D.test T.a).slope.call t ≤ (h.law T.a).call t := by
  rw [g.call_le h.pd.nonneg, h.law_call]
  intro x hx
  obtain ⟨u,w,_,_,hu,hw,ca,_⟩ := g.fixed x hx
  specialize ca t
  rw [map_sub, map_sub] at ca
  linarith only [hu, hw, ca, mul_le_mul_of_nonneg_right lo (len_nonneg u),
    mul_le_mul_of_nonneg_right hi (g.colen w)]

/-- Lower the strike of the tilted test to `(1-η)t`. The collar then has
at least `ηt` left on *both* omitted pieces, so both probe fees can
be evaluated at `t`, independently of the outer radius. -/
private lemma put {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ R) :
    (D.test T.a).slope.put (-t) ≤
      (h.law T.b).put (-((1 - T.η) * t)) +
        T.η / (1 + T.η) * ((D.test T.p.sq).slope.fee t + (D.test T.q.sq).slope.fee t) := by
  rw [g.put_le h.pd.nonneg]
  intro x hx
  obtain ⟨u, w, ru, rw, hu, hw, _, cb⟩ := g.fixed x hx
  let s := (1 - T.η) * t
  specialize cb (-s)
  have parity := h.parity T.b (-s)
  have beam (V) : T.b.dot V = T.a.dot V + T.η * T.q.sq.dot V := by
    simp only [Trial.b, Trial.a, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, add_mul, one_mul, add_assoc]
  rw [map_sub, map_sub, beam, beam, beam] at cb
  have split : T.a.dot (D.deg x) = T.p.sq.dot (D.deg x) + T.q.sq.dot (D.deg x) := by
    rw [Trial.a, map_add, LinearMap.add_apply]
  -- Charge x to the p-put and u, w to the two sides of the q-fee.
  have pay := add_le_add
    ((g.put_le T.p.sq_nonneg (t := t)).mp
      (le_add_of_nonneg_left ((D.test T.p.sq).slope.call_nonneg t)) x hx)
    (add_le_add ((g.call_le T.q.sq_nonneg (t := t)).mp le_rfl u ru)
      ((g.put_le T.q.sq_nonneg (t := t)).mp le_rfl w rw))
  have hs : 0 ≤ s := mul_nonneg (sub_nonneg.mpr h.small.le) lo
  -- Apply the collar at t, then use (1 + η)a = b + η p².
  have left := hu.trans (mul_le_mul_of_nonneg_right (neg_le_neg hi) (len_nonneg u))
  have right := hw.trans (mul_le_mul_of_nonneg_right (neg_le_neg hi) (g.colen w))
  apply le_of_mul_le_mul_left _ (add_pos zero_lt_one h.pos)
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (add_pos zero_lt_one h.pos).ne']
  unfold SLaw.fee
  dsimp only [s] at hs cb parity
  linarith only [left, right, cb, parity, congrArg (T.η * ·) split,
    mul_le_mul_of_nonneg_left pay h.pos.le,
    mul_nonneg hs (g.colen w), mul_nonneg (mul_nonneg h.pos.le lo) (g.colen x),
    mul_nonneg h.pos.le ((h.law T.b).put_nonneg (-((1 - T.η) * t)))]

private lemma coarse_fee {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ R) :
    (D.test T.a).slope.fee t ≤ h.reserve.fee ((1 - T.η) * t) +
      T.η / (1 + T.η) * ((D.test T.p.sq).slope.fee t + (D.test T.q.sq).slope.fee t) := by
  have le : (1 - T.η) * t ≤ t := mul_le_of_le_one_left lo (sub_le_self _ h.pos.le)
  have cmp := (g.call h ((neg_nonpos.mpr g.scale).trans lo) hi).trans
    ((h.law T.a).call_antitone le)
  refine le_trans (add_le_add cmp (g.put h lo hi)) ?_
  rw [← add_assoc]
  exact add_le_add (h.reserve_pays _ (mul_nonneg (sub_nonneg.mpr h.small.le) lo)) le_rfl

/-- With zero mean, call dominance alone controls both halves. -/
private lemma sharp_fee {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ R) (hz : T.μ T.a = 0) :
    (D.test T.a).slope.fee t ≤ (h.law T.a).fee t := by
  refine add_le_add (g.call h ((neg_nonpos.mpr g.scale).trans lo) hi) ?_
  have cmp := g.call h (neg_le_neg hi) ((neg_nonpos.mpr lo).trans g.scale)
  have fin := g.growth.test h.pd.nonneg
  rw [fin.slope_call, h.law_call] at cmp
  rw [fin.slope_put, Deg.put, Deg.score, Deg.deg_test, g.top, map_zero]
  have eq := h.parity T.a (-t)
  rw [hz, ← g.mass, total] at eq
  linarith only [eq, cmp]

omit g in
private lemma integrate {a c p q : SLaw} {r b : ℝ} (hR : 0 ≤ R) (hb : 0 < b)
    (heap : ∀ {t}, 0 ≤ t → t ≤ R → a.fee t ≤ c.fee (b * t) + r * (p.fee t + q.fee t)) :
    a.head R ≤ b⁻¹ * c.head (b * R) + r * (p.head R + q.head R) := by
  have hp := p.fee_continuous.intervalIntegrable 0 R (μ := volume)
  have hq := q.fee_continuous.intervalIntegrable 0 R (μ := volume)
  have hpq := (hp.add hq).const_mul r
  have hc : IntervalIntegrable (fun t => c.fee (b * t)) volume 0 R :=
    (c.fee_continuous.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 R
  have hi := intervalIntegral.integral_mono_on hR
    (a.fee_continuous.intervalIntegrable ..) (hc.add hpq) (fun _ ht => heap ht.1 ht.2)
  rw [intervalIntegral.integral_add hc hpq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hp hq, intervalIntegral.integral_comp_mul_left _ hb.ne',
    mul_zero, smul_eq_mul] at hi
  simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le (mul_nonneg hb.le hR)]
    at hi
  exact hi

theorem sharp (hz : T.μ T.a = 0) (sq : (h.law T.a).Square)
    : (D.test T.a).slope.head R ≤ (h.law T.a).ms / 2 :=
  le_trans
    (setIntegral_mono_on (SLaw.fee_continuous _).integrableOn_Ioc
      (SLaw.fee_continuous _).integrableOn_Ioc measurableSet_Ioc
      (fun _ ht => g.sharp_fee h ht.1.le ht.2 hz))
    (sq.head_le R)

/-- A budget independent of site and scale, using both EI payments simultaneously. -/
theorem coarse
    : (D.test T.a).slope.head R - T.rate * (D.test T.a).s ≤ h.budget E := by
  unfold Trial.rate Valid.budget
  have hb := sub_pos.mpr h.small
  have ref := integrate g.scale hb (g.coarse_fee h)
  have head (p : Probe v) : (D.test p.sq).slope.head R ≤ (D.test p.sq).s := by
    have fin := g.growth.test p.sq_nonneg
    simpa [fin.slope_ms] using fin.slope_square.head_le R
  have reserve := mul_le_mul_of_nonneg_left (h.square_reserve.head_le ((1 - T.η) * R))
    (inv_nonneg.mpr hb.le)
  have paid := ref.trans (add_le_add reserve
      (mul_le_mul_of_nonneg_left
        (add_le_add ((head T.p).trans (le_sub_iff_add_le.mpr g.pay_p))
          ((head T.q).trans (le_sub_iff_add_le.mpr g.pay_q)))
        (div_nonneg h.pos.le (add_pos zero_lt_one h.pos).le)))
  linarith only [paid]

end Site
end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
