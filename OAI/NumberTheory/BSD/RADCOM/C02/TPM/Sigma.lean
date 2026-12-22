/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Disintegration of means

All expectations total as in RC.Mean; order respected only on bounded
functions. `Typical.disintegration` lifts limits of means on the fibers of
a family of sets, to a mean on ultralimits supported on every full-measure
event. It follows by testing the reverse Fatou bound on constant sequences.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open Filter Set Topology

namespace OAI.NumberTheory.BSD.RADCOM.TPM

lemma lim_abs {I : Type*} (u : Ultrafilter I) {g : I → ℝ} {C : ℝ}
    (h : ∀ᶠ i in u.toFilter, |g i| ≤ C) :
    Tendsto g u (𝓝 (limUnder u.toFilter g)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (u.map g) (le_principal_iff.mpr (h.mono fun _ hi => abs_le.mp hi))
  exact tendsto_nhds_limUnder ⟨x,hx⟩

variable {T : Type*} {P : T → Type*}

def Controlled (u : Ultrafilter T) (g : Sigma P → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in u.toFilter, ∀ p, |g ⟨t,p⟩| ≤ C

structure Typical (u : Ultrafilter T) (μ : ∀ t, Mean (P t)) where
  f : Ultrafilter (Sigma P)
  fst : f.map Sigma.fst = u
  nonnull (A : Set (Sigma P)) (hA : A ∈ f)
    : 0 < limUnder u.toFilter (fun t => (μ t).avg (fun p => A.indicator (fun _ => (1 : ℝ)) ⟨t, p⟩))

variable {u : Ultrafilter T} {μ : ∀ t, Mean (P t)} {g : Sigma P → ℝ}

lemma Typical.tendsto_u (s : Typical u μ) :
    Tendsto Sigma.fst s.f.toFilter u.toFilter := by
  change (s.f.map Sigma.fst).toFilter ≤ _
  rw [s.fst]

namespace Controlled

lemma of_bounded (hg : Mean.Bounded g) : Controlled u g := by
  obtain ⟨C,hC⟩ := hg
  exact ⟨C, .of_forall fun _ _ => hC _⟩

lemma bounded (hg : Controlled u g) :
    ∀ᶠ t in u.toFilter, Mean.Bounded (fun p => g ⟨t,p⟩) := by
  obtain ⟨C,hC⟩ := hg
  exact hC.mono fun _ ht => ⟨C,ht⟩

lemma neg (hg : Controlled u g) : Controlled u (fun i => -g i) := by
  simpa only [Controlled, abs_neg]

lemma tendsto_mean (hg : Controlled u g) (μ : ∀ t, Mean (P t)) :
    Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u
      (𝓝 (limUnder u.toFilter (fun t => (μ t).avg (fun p => g ⟨t,p⟩)))) := by
  obtain ⟨C,hC⟩ := hg
  apply lim_abs _ (C := C)
  exact hC.mono fun t ht => abs_le.mpr
    ⟨(μ t).ge_const ⟨C,ht⟩ fun p => (abs_le.mp (ht p)).1,
     (μ t).le_const ⟨C,ht⟩ fun p => (abs_le.mp (ht p)).2⟩

lemma tendsto (hg : Controlled u g) (s : Typical u μ) :
    Tendsto g s.f (𝓝 (limUnder s.f.toFilter g)) := by
  obtain ⟨C,hC⟩ := hg
  exact lim_abs _ ((s.tendsto_u.eventually hC).mono fun i hi => hi i.2)

lemma lim_bounded (hg : Controlled u g) (μ : ∀ t, Mean (P t)) :
    Mean.Bounded (fun s : Typical u μ => limUnder s.f.toFilter g) := by
  obtain ⟨C,hC⟩ := hg
  exact ⟨C, fun s => le_of_tendsto ((Controlled.tendsto ⟨C,hC⟩ s).abs)
    ((s.tendsto_u.eventually hC).mono fun i hi => hi i.2)⟩

end Controlled

namespace Typical

private def ind (A : Set (Sigma P)) : Sigma P → ℝ := A.indicator (fun _ => 1)

private lemma ibdd (A : Set (Sigma P)) : Mean.Bounded (ind A) :=
  ⟨1, fun i => by by_cases hi : i ∈ A <;> simp [ind, hi]⟩

lemma tendsto_zero (s : Typical u μ)
    (hb : ∀ᶠ t in u.toFilter, Mean.Bounded (fun p => g ⟨t,p⟩))
    (hn : ∀ᶠ t in u.toFilter, ∀ p, 0 ≤ g ⟨t,p⟩)
    (hz : Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u (𝓝 0)) :
    Tendsto g s.f (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => (s.tendsto_u.eventually hn).mono fun i hi => ha.trans_le (hi i.2), ?_⟩
  intro ε hε
  by_contra hf
  let A := {i | ¬ g i < ε}
  have hp := s.nonnull A (Ultrafilter.compl_mem_iff_notMem.mpr hf)
  have hc := Controlled.of_bounded (u := u) (ibdd A)
  refine (mul_pos hε hp).not_ge (le_of_tendsto_of_tendsto
    ((hc.tendsto_mean μ).const_mul ε) hz ?_)
  filter_upwards [hb, hn, hc.bounded] with t hb' hn' hc'
  rw [← Mean.const_mul]
  refine (μ t).mono (hc'.const_mul ε) hb' fun p => ?_
  by_cases hi : (⟨t,p⟩ : Sigma P) ∈ A
  · simpa [ind, hi] using (not_lt.mp hi)
  · simpa [ind, hi] using hn' p

variable (u μ)

private def prob (A : Set (Sigma P)) : ℝ :=
  limUnder u.toFilter (fun t => (μ t).avg (fun p => ind A ⟨t, p⟩))

private lemma prob_lim (A : Set (Sigma P)) :
    Tendsto (fun t => (μ t).avg (fun p => ind A ⟨t,p⟩)) u (𝓝 (prob u μ A)) :=
  (Controlled.of_bounded (ibdd A)).tendsto_mean μ

private lemma prob_zero (A : Set (Sigma P))
    (h : ∀ᶠ t in u.toFilter, ∀ p, (⟨t,p⟩ : Sigma P) ∉ A) :
    prob u μ A = 0 := by
  refine tendsto_nhds_unique (prob_lim ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with t ht
  simp [ind, ht]

private lemma ib (A : Set (Sigma P)) (t : T) : Mean.Bounded (fun p => ind A ⟨t,p⟩) :=
  (ibdd A).comp _

private lemma prob_mono {A B : Set (Sigma P)} (h : A ⊆ B) : prob u μ A ≤ prob u μ B :=
  le_of_tendsto_of_tendsto' (prob_lim ..) (prob_lim ..) fun t =>
    (μ t).mono (ib ..) (ib ..) fun p => by
      generalize (⟨t,p⟩ : Sigma P) = i
      by_cases ha : i ∈ A
      · simp [ind, ha, h ha]
      · by_cases hb : i ∈ B <;> simp [ind, ha, hb]

private def full : Filter (Sigma P) where
  sets := {A | prob u μ (Aᶜ) ≤ 0}
  univ_sets := (prob_zero u μ univᶜ (.of_forall fun _ _ h => h trivial)).le
  sets_of_superset {A B} hA h := (prob_mono u μ (compl_subset_compl.mpr h)).trans hA
  inter_sets {A B} hA hB :=
    le_trans
      (le_of_tendsto_of_tendsto' (prob_lim u μ (A ∩ B)ᶜ) ((prob_lim u μ Aᶜ).add (prob_lim u μ Bᶜ))
        fun t => by
          rw [← Mean.add]
          refine (μ t).mono (ib ..) ((ib ..).add (ib ..)) ?_
          intro p
          generalize (⟨t, p⟩ : Sigma P) = i
          by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ind, ha, hb])
      (add_nonpos hA hB)

private def of_full (w : Ultrafilter (Sigma P)) (hw : w.toFilter ≤ full u μ) : Typical u μ where
  f := w
  fst := by
    apply Ultrafilter.coe_le_coe.mp
    intro A hA
    refine hw ((prob_zero _ _ (Sigma.fst ⁻¹' A)ᶜ ?_).le)
    exact (show ∀ᶠ t in u.toFilter, t ∈ A from hA).mono fun _ ht _ h => h ht
  nonnull A hA := by
    by_contra! h
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (hw (show prob u μ Aᶜᶜ ≤ 0 by rw [compl_compl]; exact h)) hA

open scoped Classical

private def Rich (e : ℕ → Set (Sigma P)) (a : Set (Sigma P)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ᶠ n in atTop, d ≤ prob u μ (a ∩ e n)

private def block (e : ℕ → Set (Sigma P)) (t : Finset ℕ) : Set (Sigma P) :=
  {x | ∃ m ∈ t, x ∈ e m}

variable {u μ} {e : ℕ → Set (Sigma P)}

/-- A finite union almost maximizing the tail mass captures at least half the
recurring mass. This keeps the intersection positive at every finite stage. -/
private lemma Rich.step {a} (ha : Rich u μ e a) (k : ℕ) :
    ∃ t : Finset ℕ, (∀ n ∈ t, k ≤ n) ∧ Rich u μ e (a ∩ block e t) := by
  obtain ⟨d, hd, ha⟩ := ha
  let s := (fun t => prob u μ (block e t)) '' {t | ∀ n ∈ t, k ≤ n}
  have sbdd : BddAbove s := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact le_of_tendsto' (prob_lim ..) fun j =>
      (μ j).le_const (ib ..) fun i => by simp only [ind, indicator_apply]; split <;> norm_num
  obtain ⟨_, ⟨t, ht, rfl⟩, hlo⟩ := exists_lt_of_lt_csSup
    (show s.Nonempty from ⟨_, ∅, by simp, rfl⟩)
    (show sSup s - d / 2 < sSup s by linarith)
  refine ⟨t, ht, d / 2, by linarith, (ha.and_eventually (eventually_ge_atTop k)).mono ?_⟩
  rintro n ⟨hn, hkn⟩
  have hhi : prob u μ (block e (insert n t)) ≤ sSup s :=
    le_csSup sbdd ⟨insert n t, by simpa [hkn] using ht, rfl⟩
  have inc : prob u μ (a ∩ e n) + prob u μ (block e t) ≤
      prob u μ ((a ∩ block e t) ∩ e n) + prob u μ (block e (insert n t)) := by
    refine le_of_tendsto_of_tendsto' ((prob_lim ..).add (prob_lim ..))
      ((prob_lim ..).add (prob_lim ..)) fun j => ?_
    rw [← Mean.add, ← Mean.add]
    refine (μ j).mono ((ib ..).add (ib ..)) ((ib ..).add (ib ..)) fun i => ?_
    generalize (⟨j, i⟩ : Sigma P) = x
    have mem : x ∈ block e (insert n t) ↔ x ∈ e n ∨ x ∈ block e t := by
      simp only [block, mem_ofPred_eq, Finset.exists_mem_insert]
    by_cases ha : x ∈ a <;> by_cases he : x ∈ e n <;> by_cases hb : x ∈ block e t <;>
      simp [ind, mem, ha, he, hb]
  linarith

/-- The full-measure filter and all finite intersections have a common extension. -/
private lemma rich_extract {a} (ha : Rich u μ e a) :
    ∃ v : Typical u μ, ∃ᶠ n in atTop, ∀ᶠ p in v.f, p ∈ e n := by
  choose t ht hr using fun (a : Subtype (Rich u μ e)) (k : ℕ) => a.prop.step k
  let b : ℕ → Subtype (Rich u μ e) := Nat.rec ⟨a, ha⟩ fun k a => ⟨_, hr a k⟩
  have dec : Antitone (fun k => (b k).val) :=
    antitone_nat_of_succ_le fun _ => Set.inter_subset_left
  let l := (⨅ k, 𝓟 (b k).val) ⊓ full u μ
  have : NeBot l := by
    refine (hasBasis_iInf_principal dec.directed_ge).inf_neBot_iff.mpr ?_
    intro k _ A hA
    obtain ⟨d, hd, h⟩ := (b k).prop
    obtain ⟨n, hn⟩ := h.exists
    by_contra he
    have sub : (b k).val ∩ e n ⊆ Aᶜ := fun x hx h => he ⟨x, hx.1, h⟩
    exact hd.not_ge (hn.trans ((prob_mono _ _ sub).trans hA))
  let v := Ultrafilter.of l
  have von (k : ℕ) : ∀ᶠ p in v, p ∈ (b k).val :=
    le_principal_iff.mp ((Ultrafilter.of_le l).trans (inf_le_left.trans (iInf_le _ k)))
  refine ⟨of_full _ _ v ((Ultrafilter.of_le l).trans inf_le_right),
    frequently_atTop.mpr (fun k => ?_)⟩
  by_contra h
  have hno : ∀ᶠ p in v, ∀ n ∈ t (b k) k, p ∉ e n := by
    refine (eventually_all_finset _).mpr fun n hn => ?_
    rw [← Ultrafilter.frequently_iff_eventually]
    exact not_eventually.mp fun h' => h ⟨n, ht (b k) k n hn, h'⟩
  obtain ⟨p, hp, hq⟩ := ((von (k+1)).and hno).exists
  obtain ⟨m, hm, hpm⟩ := hp.2
  exact hq m hm hpm

variable (u μ)

private def Test (b : Typical u μ → ℝ) : Prop :=
  ∃ (s : ℕ → (t : T) → P t → ℝ) (C : ℝ),
    (∀ᶠ n in atTop, ∀ᶠ j in u, Mean.Bounded (s n j) ∧
      (∀ i, s n j i ≤ C) ∧ 0 ≤ (μ j).avg (s n j)) ∧
    ∀ v x, b v < x → ∀ᶠ n in atTop, ∀ᶠ (p : Sigma P) in v.f, s n p.1 p.2 ≤ x

private lemma test_zero : Test u μ 0 := by
  refine ⟨fun _ _ _ => 0, 0, ?_, fun v x hx => ?_⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      ⟨.const 0, fun _ => le_rfl, by simp⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hx.le

private lemma test_add (b c) (hb : Test u μ b) (hc : Test u μ c) :
    Test u μ (b+c) := by
  obtain ⟨s, C, hb, h⟩ := hb
  obtain ⟨t, D, hc, g⟩ := hc
  refine ⟨fun n j i => s n j i + t n j i, C+D, ?_, fun v x hx => ?_⟩
  · filter_upwards [hb, hc] with n hn hn'
    filter_upwards [hn, hn'] with j hj hj'
    exact ⟨hj.1.add hj'.1, fun i => add_le_add (hj.2.1 i) (hj'.2.1 i), by
      rw [Mean.add]; exact add_nonneg hj.2.2 hj'.2.2⟩
  · change b v + c v < x at hx
    obtain ⟨y, hy, hy'⟩ := exists_between (show b v < x - c v by linarith)
    filter_upwards [h v y hy, g v (x-y) (by linarith)] with n hn hn'
    filter_upwards [hn, hn'] with p hp hp'
    linarith

private lemma test_high (b) (hb : Test u μ b) (d : ℝ) (hd : ∀ v, b v ≤ d) : 0 ≤ d := by
  by_contra! hneg
  obtain ⟨x, hx, hx'⟩ := exists_between hneg
  obtain ⟨s, C, hb, h⟩ := hb
  let e (n : ℕ) : Set (Sigma P) := {p | x < s n p.1 p.2}
  have hr : Rich u μ e Set.univ := by
    let K := max C 0 - x
    have hk : 0 < K := sub_pos.mpr (hx'.trans_le (le_max_right ..))
    refine ⟨-x/K, div_pos (neg_pos.mpr hx') hk, (hb.mono ?_).frequently⟩
    intro n hn
    rw [Set.univ_inter]
    refine ge_of_tendsto (prob_lim ..) ?_
    filter_upwards [hn] with j hj
    rw [div_le_iff₀' hk, ← sub_nonneg, sub_neg_eq_add]
    calc
      0 ≤ (μ j).avg (s n j) := hj.2.2
      _ ≤ (μ j).avg (fun i => K * ind (e n) ⟨j,i⟩ + x) := by
        refine Mean.mono _ hj.1 (((ib ..).const_mul _).add (.const _)) fun i => ?_
        simp only [ind, indicator_apply]
        split
        · rw [mul_one, show K+x=max C 0 from sub_add_cancel _ _]
          exact (hj.2.1 i).trans (le_max_left ..)
        · rename_i hi
          rw [mul_zero, zero_add]
          exact le_of_not_gt hi
      _ = _ := by rw [Mean.add, Mean.const_mul, Mean.const]
  obtain ⟨v, hv⟩ := rich_extract hr
  obtain ⟨n, hn, hn'⟩ := (hv.and_eventually (h v x ((hd v).trans_lt hx))).exists
  obtain ⟨p, hp, hp'⟩ := (hn.and hn').exists
  exact hp'.not_gt hp

/-- Outer mean with reverse Fatou property, for the fiber of ultrafilters above `u`.

The eventual finite bound in the first hypothesis is one-sided and
uniform (`C`). Absolute boundedness on each row need not be uniform.
All limit inequalities are phrased in terms of strict upper bounds
to permit extended limits. -/
abbrev Fatou (N : Mean (Typical u μ)) : Prop :=
  ∀ (s : ℕ → (t : T) → P t → ℝ) (b : Typical u μ → ℝ) (C : ℝ),
    (∀ᶠ n in atTop, ∀ᶠ j in u, Mean.Bounded (s n j) ∧ ∀ i, s n j i ≤ C) →
    Mean.Bounded b →
    (∀ v x, b v < x → ∀ᶠ n in atTop, ∀ᶠ (p : Sigma P) in v.f, s n p.1 p.2 ≤ x) →
    ∀ y, N.avg b < y → ∀ᶠ n in atTop, ∀ᶠ j in u, (μ j).avg (s n j) ≤ y

theorem exists_fatou : ∃ N, Fatou u μ N := by
  obtain ⟨N, hN⟩ := Mean.exists_by_tests _ (test_zero u μ)
    (test_add u μ) (test_high u μ)
  refine ⟨N, fun s b C hs hb h y hy => ?_⟩
  by_contra hbad
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have htest : Test u μ (fun v => b v - y) := by
    refine ⟨fun n j i => s (ψ n) j i - y, C - y, ?_, fun v x hx => ?_⟩
    · filter_upwards [hψ.tendsto_atTop.eventually hs] with n hn
      have g := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (hbad n))
      filter_upwards [hn, g] with j hj hj'
      exact ⟨hj.1.sub (.const y), fun i => sub_le_sub_right (hj.2 i) _, by
        rw [Mean.sub, Mean.const]
        exact sub_nonneg.mpr (lt_of_not_ge hj').le⟩
    · filter_upwards [hψ.tendsto_atTop.eventually (h v (x+y) (by linarith))]
        with n hn
      exact hn.mono fun _ hp => by linarith
  have hle := hN _ htest (hb.sub (.const y))
  rw [Mean.sub, Mean.const] at hle
  linarith

theorem disintegration
    : ∃ m : Mean (Typical u μ), ∀ g,
      Controlled u g
        → Tendsto
          (fun t => (μ t).avg (fun p => g ⟨t, p⟩))
          u (𝓝 (m.avg (fun s => limUnder s.f.toFilter g))) := by
  obtain ⟨m, h⟩ := exists_fatou u μ
  have upper (g : Sigma P → ℝ) (hg : Controlled u g) :
      limUnder u.toFilter (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) ≤
        m.avg (fun s => limUnder s.f.toFilter g) := by
    refine le_of_forall_gt_imp_ge_of_dense fun y hy => le_of_tendsto (hg.tendsto_mean μ) ?_
    obtain ⟨C,hC⟩ := id hg
    exact (h (fun _ t p => g ⟨t,p⟩) (fun s => limUnder s.f.toFilter g) C
      (.of_forall fun _ => hC.mono fun t ht => ⟨⟨C,ht⟩,fun p => (abs_le.mp (ht p)).2⟩)
      (hg.lim_bounded μ) (fun s x hx => .of_forall fun _ =>
        (hg.tendsto s).eventually (ge_mem_nhds hx)) y hy).exists.choose_spec
  refine ⟨m, fun g hg => ?_⟩
  have lower := upper _ hg.neg
  simp only [Mean.neg, ((hg.tendsto_mean μ).neg).limUnder_eq,
    fun s => ((hg.tendsto s).neg).limUnder_eq, neg_le_neg_iff] at lower
  rw [← le_antisymm (upper _ hg) lower]
  exact hg.tendsto_mean μ

end Typical
end OAI.NumberTheory.BSD.RADCOM.TPM
