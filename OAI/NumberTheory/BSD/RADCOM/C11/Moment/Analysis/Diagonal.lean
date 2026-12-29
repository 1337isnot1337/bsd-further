/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Assay
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Analysis.Reflection
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Flow
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TailUI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Boundary
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Sheet

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
open Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory Set Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {α : Type} [MeasurableSpace α] {T : Trial v α}

namespace Assay
variable
  (h : T.Valid)
  {u : Ultrafilter ℕ} {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
  {d : ∀ i k, Deg (L i k) (Form v)} {e : ℕ → Euler v} {E : Euler v} {M : ℕ → Type 1}
  [∀ i, RankLat (M i)]
  {raw : ∀ i, Deg (M i) ℝ} (sys : T.Assay u d e E raw)

private lemma scale_pos (k : ℕ) : 0 < K k := by unfold K; positivity

include sys h

private lemma fin (i k) : ((d i k).test T.a).EFin :=
  (sys.stage i k).test h.pd.nonneg

private lemma beyond (i k : ℕ) {r} (hr : K k ≤ r) :
    ((d i k).test T.a).slope.tailReal r ≤ (raw i).slope.tailReal r := by
  rw [SLaw.tailReal_def, SLaw.tailReal_def]
  have stage := sys.fin h i k
  have src := sys.raw_fin i
  refine setIntegral_mono_on (stage.slope_square.int_fee r)
    (src.slope_square.int_fee r) measurableSet_Ioi ?_
  intro t ht
  rw [SLaw.fee, SLaw.fee, stage.slope_call, src.slope_call, stage.slope_put, src.slope_put]
  obtain ⟨l, r⟩ := sys.tail i k t (hr.trans_lt ht)
  exact add_le_add l r

private lemma tight (k : ℕ) : Deg.ETight u (fun i => (d i k).test T.a) := by
  refine SLaw.UI2.mk ⟨T.rank,.of_forall fun i =>
    ((sys.fin h i k).slope_mass.trans (sys.rank i k)).le⟩
    (.of_forall fun i => (sys.fin h i k).slope_square) ?_
  intro ε pos
  obtain ⟨r,hr,hb⟩ := ((eventually_ge_atTop (K k)).and
    (sys.raw_tight.ui2.tails_eventually pos)).exists
  exact ⟨r,(scale_pos k).le.trans hr,hb.mono fun i => le_trans (sys.beyond h i k hr)⟩

private lemma vanishing {k : ℕ → ℕ} (hk : Tendsto k u atTop) :
    Tendsto (fun i => ((d i (k i)).test T.a).slope.tailReal (K (k i))) u (𝓝 0) := by
  have radius : Tendsto (fun i => K (k i)) u atTop :=
    tendsto_atTop_mono' _ (.of_forall fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hk)
  refine tendsto_order.2 ⟨fun _ hlo =>
    .of_forall fun _ => hlo.trans_le (SLaw.tailReal_nonneg _ _), ?_⟩
  intro ε pos
  obtain ⟨r,-,hb⟩ := sys.raw_tight.ui2.tails (half_pos pos)
  filter_upwards [radius.eventually (eventually_ge_atTop r), hb] with i hki hbi
  exact lt_of_le_of_lt ((sys.beyond h i (k i) le_rfl).trans
    (((sys.raw_fin i).slope_square.tailReal_antitone hki).trans hbi)) (half_lt_self pos)

private lemma makeNet {k : ℕ → ℕ} {b : ℝ}
    (bound : ∀ᶠ i in u, ((d i (k i)).test T.a).s ≤ b) :
    Deg.EINet u (fun i => d i (k i)) e E :=
  Deg.EINet.of_pd (.of_forall fun i => sys.stage i (k i))
    sys.e_lim tendsto_const_nhds h.pd bound

omit sys h in
private lemma payment
    {F : ℕ → Type*} [∀ i, RankLat (F i)]
    {G : Type*} [RankLat G]
    {c : RankCone u F G}
    {seqD : ∀ i, Deg (F i) (Form v)} {g : Deg G (Form v)}
    (lim : Deg.EILimit c seqD g e E)
    {a : Form v} (tn : Deg.ETight u (fun i => (seqD i).test a))
    (p q : Probe v) (he : p.sq + q.sq = a) :
    (g.test p.sq).s + E p.sq q.sq ≤ (g.test a).s := by
  subst a
  have cmp := lim.ineq_s (g := 0) (A := ((p.sq,0) : Side v Empty)) (Z := (q.sq,0))
    (fun i => nomatch i) (.pure ⟨p.sq_nonneg,le_rfl⟩ ⟨q.sq_nonneg,le_rfl⟩) tn
  rw [Deg.side_empty, Deg.side_empty, Deg.adjust_pure, Deg.cross_empty] at cmp
  exact cmp

/-- Track both estimates at once. The hypotheses of the sharp one concern
the trial law alone, so the implication can be carried through the diagonal. -/
private lemma stage_bound (k : ℕ) :
    ∀ᶠ i in u, let a := (d i k).test T.a
      a.slope.head (K k) - T.rate * a.s ≤ h.budget E + 1 / K k ∧
        (T.μ T.a = 0 → (h.law T.a).Square →
          a.slope.head (K k) ≤ (h.law T.a).ms / 2 + 1 / K k) := by
  have tn := sys.tight h k
  obtain ⟨b, hb⟩ := Deg.eNet_iff.mp (tn.net (.of_forall fun i => sys.fin h i k))
  have net := sys.makeNet h (k := fun _ => k) (hb.mono fun _ => And.right)
  obtain ⟨C, ab, len, complete, X, D, cone, _, _, lim, mass, top, fixed, _⟩ :=
    sys.lifts _ net
  let g := D.comap (Subtype.val : Iic X.full → _)
  have site : T.Site E g (K k) :=
    ⟨lim.growth, mass, top, fixed _ rfl, (scale_pos k).le,
     payment lim tn _ _ rfl, payment lim tn _ _ (add_comm ..)⟩
  have fl := lim.test_flow tendsto_const_nhds (.of_forall fun _ => h.pd.nonneg)
  have head := fl.tendsto_slope.slHead (K k)
  have slack (x : ℝ) := lt_add_of_pos_right x (one_div_pos.mpr (scale_pos k))
  refine Filter.Eventually.and ?_ (eventually_all.mpr fun hz => eventually_all.mpr fun sq => ?_)
  · exact (head.sub ((fl.tendsto_s tn).const_mul T.rate)).eventually
      (ge_mem_nhds ((site.coarse h).trans_lt (slack _)))
  · exact head.eventually (ge_mem_nhds ((site.sharp h hz sq).trans_lt (slack _)))

/-- The coarse bound buys a net. On that same net the sharp bound
will rule out escape once the trial has been identified. -/
private theorem schedule [FreeUl u] :
    ∃ (k : ℕ → ℕ) (err : ℕ → ℝ), Tendsto k u atTop ∧ Tendsto err u (𝓝 0) ∧
      Deg.EINet u (fun i => d i (k i)) e E ∧
      (T.μ T.a = 0 → (h.law T.a).Square →
        ∀ᶠ i in u, ((d i (k i)).test T.a).s ≤ (h.law T.a).ms / 2 + err i) := by
  obtain ⟨k, hk, hb⟩ := FreeUl.diagonal (sys.stage_bound h)
  let err i := 1 / K (k i) + ((d i (k i)).test T.a).slope.tailReal (K (k i))
  have slack : Tendsto (fun i => 1 / K (k i)) u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have he : Tendsto err u (𝓝 0) := by simpa only [add_zero] using slack.add (sys.vanishing h hk)
  have split (i) := (sys.fin h i (k i)).slope_square.head_add_tailReal (scale_pos (k i)).le
  simp_rw [(sys.fin h _ _).slope_ms] at split
  refine ⟨k, err, hk, he, sys.makeNet h (b := (h.budget E + 1) / (1 - T.rate)) ?_, ?_⟩
  · have lt : T.rate < 1 := by
      rw [Trial.rate, ← mul_div_assoc, div_lt_iff₀ (add_pos zero_lt_one h.pos)]
      linarith only [h.small]
    filter_upwards [hb, he.eventually (ge_mem_nhds zero_lt_one)] with i hi hi'
    apply (le_div_iff₀ (sub_pos.mpr lt)).mpr
    dsimp only [err] at hi'
    linarith only [hi.1, split i, hi']
  · intro hz sq
    filter_upwards [hb] with i hi
    dsimp only [err]
    linarith only [hi.2 hz sq, split i]

end Assay

/-! ## Scoring and cost at a large-schedule limit -/

private lemma certificate {C : Sheet} [C.Length] [C.Complete]
    {X : C.Ob} {J : Label X.End α} {D : Deg C.Cut (Form v)}
    (base : (D.comap (Subtype.val : Iic X.full → _)).EBase)
    (host : ∀ y, D.Reg y → y ≤ X.full)
    (score : J.Scored (D.test T.a) (fun x => T.a.dot (T.s x)))
    (eqn : ∀ Y : Form v, ∀ {A}, MeasurableSet A →
      (D.test Y).deg (J.cut A) = ∫ x in A, Y.dot (T.s x) ∂J.law)
    (l2 : MemLp T.s 2 J.law) :
    CostCert J D T.p T.q
      (fun x => T.p.sq.dot (T.s x)) (fun x => T.q.sq.dot (T.s x))
      (fun x => (T.p.xy T.q).dot (T.s x)) := by
  have lp (Y : Form v) : MemLp (fun x => Y.dot (T.s x)) 2 J.law :=
    l2.continuousLinearMap_comp Y.dot.toContinuousLinearMap
  refine ⟨base, host _, lp _, lp _, lp _, eqn _, eqn _, eqn _, ?_⟩
  simpa only [Trial.a, map_add, LinearMap.add_apply] using! score

private lemma cross {u : Ultrafilter ℕ}
    {F : ℕ → Type*} [∀ i, RankLat (F i)]
    {G : Type*} [RankLat G] {c : RankCone u F G}
    {d : ∀ i, Deg (F i) (Form v)} {g : Deg G (Form v)} {e E}
    (lim : Deg.EILimit c d g e E)
    (p q : Probe v)
    (tight : Deg.ETight u (fun i => (d i).test (p.sq + q.sq))) :
    CrossBound (fun _ : Unit => g) p q (E p.sq q.sq) := by
  intro ι _ f reg a b z coeff L R Z
  have ei := lim.ineq (reg ()) (.mixed p q coeff) tight
  have left := (lim.growth.side (f ()) (show 0 ≤ L from ⟨p.sq_nonneg, coeff.left⟩)).energy_nonneg
  have bill : E p.sq q.sq + g.adjust 0 (f ()) L R Z (p.k q) = g.adjust E (f ()) L R Z (p.k q) := by
    rw [Deg.adjust, Deg.adjust, Deg.cross_euler g E, ← add_sub_assoc]
  rw [Fintype.sum_unique, Fintype.sum_unique, bill]
  exact le_trans (le_add_of_nonneg_left left) ei

namespace Assay
variable
  (h : T.Valid)
  {u : Ultrafilter ℕ} {L : ℕ → ℕ → Type 1} [∀ i k, RankLat (L i k)]
  {d : ∀ i k, Deg (L i k) (Form v)} {e : ℕ → Euler v} {E : Euler v} {M : ℕ → Type 1}
  [∀ i, RankLat (M i)]
  {raw : ∀ i, Deg (M i) ℝ} (sys : T.Assay u d e E raw)

variable [FreeUl u]
include sys h

public theorem outcome [Nonempty α] : T.Outcome E := by
  obtain ⟨k, err, hk, he, net, sharp⟩ := sys.schedule h
  obtain ⟨C, ab, len, complete, X, D, cone, host, _, lim, _, top, _, large⟩ := sys.lifts _ net
  let g := D.comap (Subtype.val : Iic X.full → _)
  obtain ⟨J, law, _, tests, score⟩ := large hk

  -- A separating family identifies the vector degree on every event.
  have int : Integrable T.s J.law := law.symm ▸ h.integrable
  have eqn (Y : Form v) {A} (hA : MeasurableSet A) :
      (D.test Y).deg (J.cut A) = ∫ x in A, Y.dot (T.s x) ∂J.law := by
    have eq (Z : Form v) : (∫ x in A, Z.dot (T.s x) ∂J.law) = Z.dot (∫ x in A, T.s x ∂J.law) :=
      Z.dot.toContinuousLinearMap.integral_comp_comm int.integrableOn
    rw [Deg.deg_test, eq]
    exact congrArg Y.dot (tests.separates _ _ fun Z hz => ((score _ hz).eq hA).trans (eq _))
  have μ0 (Y : Form v) : T.μ Y = 0 := by
    have eq := eqn Y MeasurableSet.univ
    rw [J.cut_univ, setIntegral_univ, law] at eq
    rw [Trial.μ, ← eq]
    change Y.dot (g.deg ⊤) = 0
    rw [top, map_zero]
  have slope : (g.test T.a).slope = h.law T.a := by
    change ((D.test T.a).comap (Subtype.val : Iic X.full → _)).slope = _
    rw [Deg.slope_comap_Iic (fun _ => host _) (fun _ => rfl)]
    apply SLaw.ext
    rw [(score _ tests.a).slope, law]
    rfl
  have fl := lim.test_flow tendsto_const_nhds (.of_forall fun _ => h.pd.nonneg)
  have square : (h.law T.a).Square := slope ▸ fl.fin.slope_square
  refine ⟨μ0, (h.law_square _).mp square, ?_⟩

  -- Sharp regime: no escape of energy at this test.
  have tight : Deg.ETight u (fun i => (d i (k i)).test T.a) := by
    have upper := le_of_tendsto_of_tendsto fl.tendsto_s_escape
      (he.const_add _) (sharp (μ0 _) square)
    rw [← slope, fl.fin.slope_ms, add_zero] at upper
    rw [fl.tight_iff_escape]
    exact le_antisymm (by linarith only [upper]) fl.escape_nonneg

  -- Apply the cost inequality.
  intro l2
  rw [← law] at l2 ⊢
  have cert := certificate lim.base host (score _ tests.a) eqn l2
  simpa only [Fintype.sum_unique] using Cost.bound (fun _ : Unit => cert) (cross lim _ _ tight)

end Assay

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Trial
