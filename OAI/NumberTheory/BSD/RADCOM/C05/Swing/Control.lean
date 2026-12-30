/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Windup
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PulseBounds

/-!
# Control of the pulse

The two one-sided estimates at readings are strengthened here. The far
reading has bounded excess from above, the near from below, just by
the source and target comparisons respectively. So no large negative
(amplified) bleeding is possible: release and the positive low endpoint
estimate (up to a bounded cost) control q from below. Unravelling its
accounting identity bounds any positive gap z − a directly. This also
bounds both readings by comparison with the opposite one-sided bound.

The charge terms in that accounting need upper bounds on far reading
excesses also at the intersections with the charge; these follow by
the source again, noting those intersections also enjoy bounded losses
in the primary step.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Trial

open Energy Filter MeasureTheory
variable {B : Blocks} {v : Dims B} {O : Orchard v} {P : O.Path} {H : P.Hull} (A : Trial H)

/-- The simple uniform bound from comparing. -/
def speed : ℝ := A.S.cap A.D + A.loss

lemma cap_nn : 0 ≤ A.S.cap A.D := A.S.cap_nonneg A.pd.nonneg

lemma speed_nn : 0 ≤ A.speed := add_nonneg A.cap_nn A.loss_nn

namespace Run

variable {A} (R : A.Run)
variable {k : Params v A.b} {t : ℝ}

lemma far_bound (hk : Valid A.D k) {U} (hu : O.Fresh R.stage U) {C : ℝ}
    (hc : 0 ≤ C) (gl : -C ≤ A.gain R.s A.D R.stage U) :
    R.excess A.D k U ≤ A.S.cap A.D + C := by
  obtain ⟨j,V,_,hv,_,_,g⟩ := R.source hk hu
  have h := g.trans (A.gain_le R.small (add_nonneg A.pd.nonneg hk.bend_nonneg)
    (add_le_add le_rfl hk.bend_le) hv)
  have h' : R.excess A.D k U / k.2 ≤ A.S.cap A.D + C := by linarith only [gl, h]
  exact ((div_le_iff₀ hk.pos).mp h').trans
    (mul_le_of_le_one_right (add_nonneg A.cap_nn hc) hk.one)

lemma a_upper (hk : Valid A.D k) (ht : t ∈ A.window) :
    R.pulse.a k t ≤ A.speed :=
  R.far_bound hk (R.fresh ht) A.loss_nn (R.gain_lower ht)

lemma back_gain (hk : Valid A.D k) (ht : t ∈ A.window) :
    R.s * (A.gain R.s A.D R.stage (R.pick t) - R.pulse.z k t / k.2) ≤
      A.S.r (R.s • A.D) R.stage (R.pick t) -
        A.S.r (R.s • bend k) R.stage (R.pick t) := by
  have h := R.excess_lower hk le_rfl A.pd.nonneg (R.fresh ht)
  rw [zero_add, smul_zero, A.fits.r_zero] at h
  rw [mul_sub, A.gain_eq R.pos, ← mul_div_assoc]
  have h' : A.S.r (R.s • bend k) R.stage (R.pick t) - O.r R.stage (R.pick t)
      ≤ R.s * R.pulse.z k t / k.2 :=
    (le_div_iff₀' hk.pos).mpr h
  linarith only [h']

lemma z_lower (hk : Valid A.D k) (ht : t ∈ A.window) :
    - A.speed ≤ R.pulse.z k t := by
  have h := (R.back_gain hk ht).trans (A.fits.segment_gain R.small
    (smul_nonneg R.pos.le hk.bend_nonneg)
    (smul_le_smul_of_nonneg_left hk.bend_le R.pos.le)
    (smul_le_smul_of_nonneg_left R.small.le_add R.pos.le) (R.fresh ht))
  have h' : - A.speed ≤ R.pulse.z k t / k.2 := by
    unfold speed
    linarith only [le_of_mul_le_mul_left h R.pos, R.gain_lower ht]
  linarith only [(le_div_iff₀ hk.pos).mp h',
    mul_le_of_le_one_right A.speed_nn hk.one]

lemma q_lower (hk : Valid A.D k) (ht : t ∈ A.window) :
    R.pulse.q k A.l - ((A.h - A.l)*A.speed + 1) ≤ R.pulse.q k t := by
  have h := R.release_plain hk le_rfl ht.1 ht.2
  have i := intervalIntegral.integral_mono_on ht.1
    ((R.integrable hk).mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le A.covers.lt.le]
      exact Set.Icc_subset_Icc le_rfl ht.2))
    (intervalIntegrable_const (c := A.speed))
    (fun t ht' => R.a_upper hk ⟨ht'.1,ht'.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at i
  linarith only [h,i,mul_le_mul_of_nonneg_right ht.2 A.speed_nn,R.small.le]

end Run

lemma intersections_bounded :
    ∃ C ≥ (0:ℝ), ∀ᶠ R in A.fine, ∀ k : Params v A.b, Valid A.D k →
      ∀ t ∈ A.window, ∀ i, R.excess A.D k (R.pick t ⊓ A.Q.cut i) ≤ C := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i => A.D.dot (P.d (A.Q.cut i)))).bddBelow
  let m := max 0 (1-c)
  have nn : 0 ≤ m := le_max_left ..
  have he : ∀ᶠ R in A.fine, ∀ i, -m ≤ A.gain R.s A.D R.stage (A.Q.cut i) := by
    rw [eventually_all]
    intro i
    apply (A.tendsto_endpoint (A.named i)).eventually (le_mem_nhds ?_)
    have : c ≤ A.D.dot (P.d (A.Q.cut i)) := hc ⟨i,rfl⟩
    linarith only [this, show 1-c ≤ m from le_max_right ..]
  refine ⟨A.S.cap A.D + (A.speed + m), add_nonneg A.cap_nn (add_nonneg A.speed_nn nn), ?_⟩
  filter_upwards [he] with R he k hk t ht i
  apply R.far_bound hk (A.fits.fresh_inf (R.fresh ht) (R.ready i)) (add_nonneg A.speed_nn nn)
  unfold speed
  linarith only [A.gain_val R.small.endpoint R.stage (R.pick t) (A.Q.cut i),
    he i, R.gain_lower ht,
    A.gain_le R.small A.pd.nonneg R.small.le_add (A.fits.fresh_sup (R.fresh ht) (R.ready i))]

/-- At a positive gap g = z − a the one-sided bounds give |a| ≤ speed + g.
The charge therefore costs a constant plus budget times g. Its gap term
is absorbed directly because the coefficient s * budget tends to zero. -/
lemma close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in A.fine, ∀ k : Params v A.b, Valid A.D k →
      ∀ t ∈ A.window, R.pulse.z k t ≤ R.pulse.a k t + ε := by
  obtain ⟨i, _, hi⟩ := A.intersections_bounded
  obtain ⟨c, _, hc⟩ := A.low_bounded
  let K := A.Q.size * i + c + ((A.h - A.l)*A.speed + 1) + A.budget * A.speed
  filter_upwards [hi, hc, (A.step.mul_const K).eventually (ge_mem_nhds
    (by simpa using half_pos he : 0*K < ε/2)),
    (A.step.mul_const A.budget).eventually (ge_mem_nhds (by norm_num : 0*A.budget < 1/2))]
    with R hi hc small hs k hk t ht
  by_contra! h
  let g := R.pulse.z k t - R.pulse.a k t
  have hg : 0 < g := sub_pos.mpr ((lt_add_of_pos_right _ he).trans h)
  have cost : |R.pulse.a k t| ≤ A.speed + g := abs_le'.mpr
    ⟨(R.a_upper hk ht).trans (le_add_of_nonneg_right hg.le), by
      unfold g; linarith only [R.z_lower hk ht]⟩
  have net : A.Q.net t (R.excess A.D k) (R.pick t) ≤ A.Q.size*i + A.budget * (A.speed + g) := by
    refine add_le_add (A.Q.sum_le (hi k hk t ht)) ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul (A.slope_abs ht) cost (abs_nonneg _) A.budget_nn
  have gap : g ≤ R.s * (K + A.budget * g) := by
    rw [← div_le_iff₀' R.pos]
    unfold g K
    rw [← neg_sub, neg_div]
    linarith only [R.q_lower hk ht, hc k hk, R.q_eq k t, net]
  have ge : ε < g := by unfold g; linarith only [h]
  linarith only [ge, gap, small, mul_le_mul_of_nonneg_right hs hg.le]

/-! Finally show that the run's optimizing value upper bounds scores
on **all** limiting degrees up to a small error. This handles another
uniformity, as the competitor is allowed to depend on the run. -/

open OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

lemma tendsto_rank {U} (hu : P.Named U) :
    Tendsto (fun R => A.S.r (R.s • A.D) R.stage U) A.fine (𝓝 (P.r U)) := by
  have t := (A.step.mul (A.tendsto_endpoint hu)).add_const (P.r U)
  rw [zero_mul, zero_add] at t
  apply t.congr'
  filter_upwards [A.fresh_late hu] with R h
  rw [A.gain_eq R.pos, h.2, sub_add_cancel]

lemma tendsto_obj {U} (hu : P.Named U) (b : ℝ) :
    Tendsto (fun z : A.Run × ℝ => A.obj z.1.s z.1.stage z.2 U) (A.fine ×ˢ 𝓝 b)
      (𝓝 (A.prize.score A.D b (H.cut U, P.d U))) := by
  rw [A.prize_score _ _ hu]
  refine ((A.tendsto_endpoint hu).comp tendsto_fst).add ?_
  unfold Charge.net
  exact (tendsto_finsetSum _ fun a _ =>
    ((A.tendsto_rank (P.named_inf hu (A.named a))).comp tendsto_fst).const_mul _).add
      ((tendsto_const_nhds.sub tendsto_snd).mul ((A.tendsto_rank hu).comp tendsto_fst))

lemma challenger (b : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ U, P.Named U ∧ ∀ x ∈ closure H.graph,
      A.prize.score A.D b x ≤ A.prize.score A.D b (H.cut U, P.d U) + δ := by
  let f := A.prize.score A.D b
  have ne : H.graph.Nonempty := ⟨_, ⊤, P.named_top, rfl⟩
  have bd : BddAbove (f '' H.graph) :=
    ⟨_, by
      rintro _ ⟨x, hx, rfl⟩
      exact A.prize.score_le A.basic A.pd.nonneg le_rfl (show H.Limits x.1 x.2 from
        subset_closure (s := H.graph) hx)⟩
  let c := sSup (f '' H.graph)
  obtain ⟨_, ⟨_, ⟨U, hu, rfl⟩, rfl⟩, hc⟩ :=
    exists_lt_of_lt_csSup (ne.image f) (show c - δ < c by linarith)
  have ct : Continuous f := by unfold f Path.Hull.Prize.score; fun_prop
  refine ⟨U, hu, fun x hx => ?_⟩
  apply le_trans _ (sub_le_iff_le_add.mp hc.le)
  exact (isClosed_le ct (continuous_const (y := c))).closure_subset_iff.mpr
    (fun x hx => le_csSup bd ⟨x,hx,rfl⟩) hx

lemma strike_diff (b t : ℝ) (x) :
    A.prize.score A.D t x - A.prize.score A.D b x ≤ |t-b| := by
  have h := mul_le_mul (show b-t ≤ |t-b| by rw [abs_sub_comm]; exact le_abs_self _)
    (H.len_le A.basic x.1) (len_nonneg _) (abs_nonneg _)
  unfold Path.Hull.Prize.score
  linarith only [h]

lemma dominates {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in A.fine, ∀ t ∈ A.window, ∀ x ∈ closure H.graph,
      A.prize.score A.D t x ≤ A.obj R.s R.stage t (R.pick t) + ε := by
  -- A fixed challenger near each strike suffices throughout a neighborhood.
  -- Compactness then makes the bound simultaneous on the whole window.
  apply tube isCompact_Icc
  intro b _
  obtain ⟨U, hU, challenge⟩ := A.challenger b (half_pos he)
  let c := A.prize.score A.D b (H.cut U, P.d U)
  have t := ((A.tendsto_obj hU b).sub ((A.step.comp tendsto_fst).pow 2)).sub
    ((tendsto_snd.sub_const b).abs)
  have e : c - ε/2 < c - 0^2 - |b-b| := by simp [he]
  have val := (t.eventually (le_mem_nhds e)).filter_mono
    (Filter.prod_mono le_rfl (nhdsWithin_le_nhds (s := A.window)))
  filter_upwards [val, tendsto_fst.eventually (A.fresh_late hU),
    tendsto_snd.eventually self_mem_nhdsWithin]
    with z val fr ht x hx
  simp only [c, Function.comp_apply] at val
  linarith only [z.1.near ht fr.1, val, challenge x hx, A.strike_diff b z.2 x]

end OAI.NumberTheory.BSD.RADCOM.Orchard.Trial
