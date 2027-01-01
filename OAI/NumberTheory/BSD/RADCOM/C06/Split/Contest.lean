/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Energy
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTail

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology
noncomputable section

@[expose] public section

def Narrow (σ : SLaw) (δ : ℝ) : Prop := ∃ t, σ.Lower t ∧ σ.Upper (t + δ)

structure Contest (G S : Type*) [MeasurableSpace G] where
  Valid : S → Prop
  left : S → SLaw
  right : S → SLaw
  law : S → FiniteMeasure G
  part : S → Set G → SLaw

end

variable {S : Type*}

namespace Contest

variable {G : Type*} [MeasurableSpace G] (c : Contest G S)

@[expose] public section

def total (x : S) : SLaw := c.left x * c.right x

def mass (x : S) : ℝ := (c.law x).mass

def prob [Nonempty G] (x : S) : ProbabilityMeasure G := (c.law x).normalize

structure Fork (x y z : S) : Prop where
  valid_left : c.Valid y
  valid_right : c.Valid z
  law_add : c.law x = c.law y + c.law z
  part_add {E : Set G} : MeasurableSet E → c.part x E = c.part y E + c.part z E

structure Regular : Prop where
  mass {x} : c.Valid x → c.mass x = (c.left x).mass * (c.right x).mass
  part_mass {x} {E : Set G} : c.Valid x → MeasurableSet E → (c.part x E).mass = c.law x E
  part_compl {x} {E : Set G} : c.Valid x → MeasurableSet E → c.part x E + c.part x Eᶜ = c.total x
  cut_left {x}
    : c.Valid x
      → ∀ t, ∃ y z,
        c.Fork x y z ∧ c.left y = (c.left x).restrict (Ici t)
          ∧ c.left z = (c.left x).restrict (Iio t) ∧ c.right y = c.right x ∧ c.right z = c.right x
  cut_right {x}
    : c.Valid x
      → ∀ t, ∃ y z,
        c.Fork x y z ∧ c.right y = (c.right x).restrict (Ici t)
          ∧ c.right z = (c.right x).restrict (Iio t) ∧ c.left y = c.left x ∧ c.left z = c.left x

end

public theorem mass_nonneg (x : S) : 0 ≤ c.mass x := NNReal.coe_nonneg _

variable {c} {x y z : S}

public theorem mass_add (h : c.law x = c.law y + c.law z) : c.mass x = c.mass y + c.mass z := by
  unfold mass
  rw [h]
  exact measureReal_add_apply

public theorem Regular.total_add (hc : c.Regular) (hx : c.Valid x) (h : c.Fork x y z)
    : c.total x = c.total y + c.total z := by
  rw [← hc.part_compl hx .univ, ← hc.part_compl h.valid_left .univ,
    ← hc.part_compl h.valid_right .univ, h.part_add .univ, h.part_add MeasurableSet.univ.compl,
    add_add_add_comm]

public theorem Regular.total_mass (hc : c.Regular) (hx : c.Valid x)
    : (c.total x).mass = c.mass x := by
  rw [total, SLaw.mass_mul, hc.mass hx]

private theorem Regular.narrow
    (hc : c.Regular)
    (P : S → Prop) (f : S → ℝ) (C : ℝ) (bd : ∀ x, c.Valid x → P x → f x ≤ C * c.mass x)
    (cut : ∀ x y z, c.Valid x → P x → c.Fork x y z → P y ∧ P z ∧ f x ≤ f y + f z) (hx : c.Valid x)
    (hp : P x) (hf : 0 < f x)
    {δ : ℝ} (hδ : 0 < δ)
    : ∃ y, c.Valid y ∧ P y ∧ 0 < f y ∧ Narrow (c.left y) δ ∧ Narrow (c.right y) δ := by
  -- Narrow one anchor while keeping the other law fixed.
  have one (σ τ : S → SLaw)
      (mass : ∀ {a}, c.Valid a → c.mass a = (σ a).mass * (τ a).mass)
      (split : ∀ {a}, c.Valid a → ∀ t, ∃ y z, c.Fork a y z ∧
        σ y = (σ a).restrict (Ici t) ∧ σ z = (σ a).restrict (Iio t) ∧ τ y = τ a ∧ τ z = τ a)
      {a} (ha : c.Valid a) (hpa : P a) (hfa : 0 < f a) :
      ∃ y, (c.Valid y ∧ P y ∧ τ y = τ a) ∧ 0 < f y ∧ Narrow (σ y) δ := by
    -- Consider right tails retaining at least half the initial score.
    let T : Set ℝ := {t | ∃ b, c.Valid b ∧ P b ∧ τ b = τ a ∧ f a / 2 ≤ f b ∧
      σ b = (σ a).restrict (Ici t)}
    have bound {b E} (hb : c.Valid b) (pb : P b) (e : τ b = τ a)
        (r : σ b = (σ a).restrict E) : f b ≤ C * (τ a).mass * (σ a).μ.real E := by
      rw [mul_right_comm, ← SLaw.mass_restrict, ← r, ← e, mul_assoc, ← mass hb]
      exact bd b hb pb
    have ne : T.Nonempty := by
      have low := ((σ a).Ici_atBot.const_sub (σ a).mass).const_mul (C * (τ a).mass)
      rw [sub_self, mul_zero] at low
      obtain ⟨t, ht⟩ := (low.eventually (gt_mem_nhds (half_pos hfa))).exists
      obtain ⟨b, d, fork, eb, ed, tb, td⟩ := split ha t
      obtain ⟨pb, pd, h⟩ := cut a b d ha hpa fork
      have hd := bound fork.valid_right pd td ed
      rw [SLaw.Iio_eq] at hd
      have small : f d < f a / 2 := hd.trans_lt ht
      exact ⟨t, b, fork.valid_left, pb, tb, by linarith only [h, small], eb⟩
    have hT : BddAbove T := by
      have high := (σ a).Ici_atTop.const_mul (C * (τ a).mass)
      rw [mul_zero] at high
      obtain ⟨u, hu⟩ := eventually_atTop.mp (high.eventually (gt_mem_nhds (half_pos hfa)))
      refine ⟨u, ?_⟩
      rintro t ⟨b, hb, pb, tb, fb, eb⟩
      exact le_of_not_gt fun h => (mem_Iio.mp (hu t h.le)).not_ge (fb.trans (bound hb pb tb eb))
    -- From just below the supremum a δ-step must lose score to the slice.
    obtain ⟨t, ⟨b, hb, pb, tb, fb, eb⟩, ht⟩ := exists_lt_of_lt_csSup ne (sub_lt_self _ hδ)
    obtain ⟨d, y, fork, ed, ey, td, ty⟩ := split hb (t + δ)
    obtain ⟨pd, py, h⟩ := cut b d y hb pb fork
    refine ⟨y, ⟨fork.valid_right, py, ty.trans tb⟩, ?_, ?_⟩
    · by_contra! hy
      apply (sub_lt_iff_lt_add.mp ht).not_ge
      refine le_csSup hT ⟨d, fork.valid_left, pd, td.trans tb,
        fb.trans (h.trans (add_le_of_nonpos_right hy)), ?_⟩
      rw [ed, eb]
      apply SLaw.ext
      exact (Measure.restrict_restrict measurableSet_Ici).trans
        (congrArg _
          (inter_eq_self_of_subset_left (Ici_subset_Ici.mpr (le_add_of_nonneg_right hδ.le))))
    · rw [ey, eb]
      exact ⟨t, ae_restrict_of_ae (ae_restrict_mem measurableSet_Ici),
        (ae_restrict_mem measurableSet_Iio).mono fun _ ht => le_of_lt ht⟩
  obtain ⟨w, ⟨hw, hpw, -⟩, hfw, hl⟩ := one c.left c.right hc.mass hc.cut_left hx hp hf
  obtain ⟨u, ⟨hu, hpu, e⟩, hfu, hr⟩ :=
    one c.right c.left (fun h => (hc.mass h).trans (mul_comm ..)) hc.cut_right hw hpw hfw
  exact ⟨u, hu, hpu, hfu, e ▸ hl, hr⟩

variable {p : ProbabilityMeasure G}

/-- The edge law is proportional to `p`, including rank-zero case. -/
@[expose]
public def Matches (c : Contest G S) (p : ProbabilityMeasure G) (x : S) : Prop :=
  c.law x = (c.law x).mass • p.toFiniteMeasure

public theorem Matches.smul (hx : c.Matches p x) (k : ℝ≥0) (h : c.law y = k • c.law x)
    : c.Matches p y := by
  have hm : (c.law y).mass = k * (c.law x).mass := h ▸ FiniteMeasure.smul_apply k (c.law x) univ
  rw [Matches, hm, mul_smul, ← hx, h]

public theorem Matches.apply (hx : c.Matches p x) (E : Set G)
    : c.law x E = (c.law x).mass * p E := by
  conv_lhs => rw [hx]
  exact FiniteMeasure.smul_apply _ _ _

variable [Nonempty G]

public theorem matches_prob (c : Contest G S) (x : S) : c.Matches (c.prob x) x :=
  (c.law x).self_eq_mass_smul_normalize

public theorem Matches.prob (hx : c.Matches p x) (h : 0 < c.mass x) : c.prob x = p := by
  refine ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun E hE => ?_
  have hpos : 0 < (c.law x).mass := NNReal.coe_pos.mp h
  exact mul_left_cancel₀ hpos.ne' (((c.matches_prob x).apply E).symm.trans (hx.apply E))

public theorem matches_of_eq (h : 0 < c.mass x → c.prob x = p) : c.Matches p x := by
  rcases (c.mass_nonneg x).eq_or_lt with eq | lt
  · unfold Matches
    conv_lhs => rw [c.matches_prob x]
    rw [NNReal.coe_eq_zero.mp eq.symm, zero_smul, zero_smul]
  · exact h lt ▸ c.matches_prob x

variable [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]

@[expose]
public def MaxLaw (c : Contest G S) (p : ProbabilityMeasure G) : Prop :=
  ∀ x, c.Valid x → c.mass x * energy (c.prob x) ≤ c.mass x * energy p

variable [BorelSpace G]

/-- The energy shortfall of the parent bounds the total variance of the split.
In particular, a shortfall of at most ε per unit mass costs at most ε times the mass. -/
public theorem MaxLaw.variance_le
    (hp : c.MaxLaw p) (hy : c.Valid y) (hz : c.Valid z)
    (h : c.law x = c.law y + c.law z) :
    energyVariance (c.law y) (c.law z) ≤ c.mass x * (energy p - energy (c.prob x)) := by
  rw [energyVariance_eq, ← h, mul_sub]
  refine sub_le_sub ?_ le_rfl
  rw [mass_add h, add_mul]
  exact add_le_add (hp _ hy) (hp _ hz)

public theorem MaxLaw.matches_left
    (hp : c.MaxLaw p) (hx : c.Matches p x) (hy : c.Valid y) (hz : c.Valid z)
    (h : c.law x = c.law y + c.law z)
    : c.Matches p y := by
  refine matches_of_eq fun hpos => ?_
  have hxpos : 0 < c.mass x := (mass_add h).symm ▸ add_pos_of_pos_of_nonneg hpos (c.mass_nonneg z)
  rw [← hx.prob hxpos, prob, prob, h]
  refine normalize_eq_of_variance_nonpos _ _ ?_ hpos
  refine (hp.variance_le hy hz h).trans ?_
  rw [hx.prob hxpos, sub_self, mul_zero]

public theorem MaxLaw.matches_add
    (hp : c.MaxLaw p) (hx : c.Matches p x) (hy : c.Valid y) (hz : c.Valid z)
    (h : c.law x = c.law y + c.law z)
    : c.Matches p y ∧ c.Matches p z :=
  ⟨hp.matches_left hx hy hz h, hp.matches_left hx hz hy (h.trans (add_comm _ _))⟩

private def scores (c : Contest G S) : Set ℝ :=
  (fun x => energy (c.prob x)) '' {x | c.Valid x ∧ 0 < c.mass x}

private theorem Regular.narrow_score
    (hc : c.Regular) (hne : (c.scores).Nonempty)
    (t : ℝ) (ht : t < sSup c.scores)
    (δ : ℝ) (hδ : 0 < δ)
    : ∃ x,
      c.Valid x ∧ 0 < c.mass x ∧ t < energy (c.prob x) ∧ Narrow (c.left x) δ
        ∧ Narrow (c.right x) δ := by
  obtain ⟨_, ⟨x, ⟨hx, hxpos⟩, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne ht
  obtain ⟨w, hw, -, hfw, hn⟩ :=
    hc.narrow
      (fun _ => True)
      (fun y => c.mass y * (energy (c.prob y) - t))
      (2 - t)
      (fun y _ _ =>
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (energy_le_two (c.prob y)) t)
          (c.mass_nonneg y)).trans_eq (mul_comm _ _))
      (fun x y z _ _ h => ⟨
        trivial,
        trivial,
        by
          rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, ← mass_add h.law_add]
          unfold Contest.mass prob
          rw [h.law_add]
          exact sub_le_sub_right (energy_add_le _ _) _
      ⟩)
      hx trivial (mul_pos hxpos (sub_pos.mpr hxlt)) hδ
  have hwlt := pos_of_mul_pos_right hfw (c.mass_nonneg w)
  exact ⟨w, hw, pos_of_mul_pos_left hfw hwlt.le, sub_pos.mp hwlt, hn⟩

/--
Maximizer concentrated at unit slopes for both anchors.
`hcomp` will follow from shifting, scaling and the arithmetic ultralimit property.
-/
public theorem Regular.exists_max
    (hc : c.Regular) (hne : ∃ x, c.Valid x ∧ 0 < c.mass x)
    (hcomp : ∀ (δ : ℕ → ℝ),
      (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0)
        → ∀ (w : ℕ → S),
          (∀ n, c.Valid (w n)) → (∀ n, 0 < c.mass (w n)) → (∀ n, Narrow (c.left (w n)) (δ n))
            → (∀ n, Narrow (c.right (w n)) (δ n))
            → ∃ x,
              c.Valid x ∧ c.left x = 1 ∧ c.right x = 1
                ∧ ∃ f : Filter ℕ,
                  f.NeBot ∧ f ≤ atTop ∧ Tendsto (fun n => c.prob (w n)) f (𝓝 (c.prob x)))
    : ∃ x, c.Valid x ∧ c.left x = 1 ∧ c.right x = 1 ∧ c.MaxLaw (c.prob x) := by
  obtain ⟨δ, -, hδ, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S := sSup c.scores
  choose w hw hm hen hl hr using fun n =>
    hc.narrow_score (Nonempty.image _ hne) (S - δ n)
      (sub_lt_self _ (hδ n)) (δ n) (hδ n)
  obtain ⟨x, hx, el, er, f, hf, htop, t⟩ := hcomp δ hδ lim w hw hm hl hr
  have ge : S ≤ energy (c.prob x) := by
    have l := (lim.mono_left htop).const_sub S
    rw [sub_zero] at l
    exact le_of_tendsto_of_tendsto' l ((continuous_energy.tendsto _).comp t) (fun n => (hen n).le)
  have bd : BddAbove c.scores := ⟨2, by rintro _ ⟨_, -, rfl⟩; exact energy_le_two _⟩
  refine ⟨x, hx, el, er, fun y hy => ?_⟩
  rcases (c.mass_nonneg y).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left ((le_csSup bd ⟨y, ⟨hy, h⟩, rfl⟩).trans ge) h.le

/-- Compare the event and the scaled total at separated tail thresholds. -/
private theorem Regular.part_tailLE
    (hc : c.Regular) (hp : c.MaxLaw p) (hx : c.Valid x) (hm : c.Matches p x)
    {E : Set G} (hE : MeasurableSet E) :
    (c.part x E).TailLE (p E • c.total x) := by
  apply SLaw.tailLE_of_lt
  intro s t hst
  by_contra! lt
  -- A strict excess survives cuts to half the gap on each anchor.
  obtain ⟨y, hy, hmy, pos, ⟨l, hl, hu⟩, ⟨r, hr, hv⟩⟩ :=
    hc.narrow (c.Matches p)
      (fun y => (c.part y E).μ.real (Ioi t) - (p E • c.total y).μ.real (Ici s))
      1
      (fun y hy _ => by
        refine sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg ?_ measureReal_nonneg)
        refine ((c.part y E).measureReal_le_mass _).trans ?_
        rw [hc.part_mass hy hE, one_mul]
        exact measureReal_mono (subset_univ E))
      (fun _ _ _ hx hm h => by
        obtain ⟨my, mz⟩ := hp.matches_add hm h.valid_left h.valid_right h.law_add
        refine ⟨my, mz, ?_⟩
        rw [h.part_add hE, hc.total_add hx h, smul_add, SLaw.μ_add, SLaw.μ_add,
          measureReal_add_apply, measureReal_add_apply, add_sub_add_comm])
      hx hm (sub_pos.mpr lt) (half_pos (sub_pos.mpr hst))
  apply (sub_pos.mp pos).not_ge
  -- The convolution has width at most t - s.
  rcases le_total s (l + r) with h | h
  · have lower : (c.total y).Lower s := (hl.mul hr).mono h
    have full : (c.total y).μ.real (Ici s) = (c.total y).mass :=
      measureReal_congr (eventuallyEqSet_univ.mpr lower)
    rw [SLaw.μ_smul, measureReal_nnreal_smul_apply, full, hc.total_mass hy]
    refine ((c.part y E).measureReal_le_mass _).trans_eq ?_
    rw [hc.part_mass hy hE, hmy.apply, NNReal.coe_mul, mul_comm, Contest.mass]
  · have upper : (c.total y).Upper t := (hu.mul hv).mono (by linarith only [h])
    rw [← hc.part_compl hy hE, SLaw.upper_add_iff] at upper
    have empty : (c.part y E).μ (Ioi t) = 0 := by
      simpa only [ae_iff, not_le, Ioi] using (show ∀ᵐ u ∂(c.part y E).μ, u ≤ t from upper.1)
    rw [Measure.real, empty, ENNReal.toReal_zero]
    exact measureReal_nonneg

/-- Conditioning estimate: the slope law on the event summand is just scaled. -/
public theorem Regular.part_eq
    (hc : c.Regular) (hp : c.MaxLaw p) (hx : c.Valid x) (hm : c.Matches p x)
    {E : Set G} (hE : MeasurableSet E)
    : c.part x E = (p E) • c.total x := by
  apply (hc.part_tailLE hp hx hm hE).antisymm
  intro t
  -- The two event laws sum to the total, as do the two scaled laws.
  have sum : p E + p Eᶜ = 1 := by
    apply NNReal.eq
    simpa using probReal_add_probReal_compl (μ := (p : Measure G)) hE
  have split : p E • c.total x + p Eᶜ • c.total x = c.total x := by
    rw [← add_smul, sum, one_smul]
  have tails := congrArg (fun a : SLaw => a.μ.real (Ici t)) (split.trans (hc.part_compl hx hE).symm)
  simp only [SLaw.μ_add] at tails
  rw [measureReal_add_apply, measureReal_add_apply] at tails
  have compl := hc.part_tailLE hp hx hm hE.compl t
  exact le_of_add_le_add_right (tails.le.trans (add_le_add le_rfl compl))

end Contest
end
end OAI.NumberTheory.BSD.RADCOM.Split
