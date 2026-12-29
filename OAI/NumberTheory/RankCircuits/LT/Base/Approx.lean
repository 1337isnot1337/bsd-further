/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
import OAI.NumberTheory.RankCircuits.XL.Auto.Congruence

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
namespace Ade

/-- Natural numbers can tend to infinity while approaching any given profinite integer
in every p-adic coordinate. -/
private lemma approximate_nat (z : Auto.ZHat) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      ∀ p : Nat.Primes, Tendsto (fun n => (u n : ℚ_[p])) atTop (𝓝 (z p : ℚ_[p])) := by
  have h : MapClusterPt z atTop (fun n : ℕ => (n : Auto.ZHat)) := by
    rw [mapClusterPt_iff_frequently]
    exact fun _ hs => frequently_atTop.mpr (Auto.exists_large_nat_mem hs)
  obtain ⟨u, hu, htop⟩ := h.exists_seq_tendsto
  refine ⟨u, htop, fun p => ?_⟩
  exact (PadicInt.isOpenEmbedding_coe.continuous.tendsto (z p)).comp (tendsto_pi_nhds.mp hu p)

-- Approximate the idempotent supported at p and subtract the archimedean component.
private lemma finite_limit (p : Nat.Primes) :
    ∃ u : ℕ → ℕ, Tendsto (fun n => (u n : Ade K) - send none (u n : B K none))
      atTop (𝓝 (send (some p) 1)) := by
  obtain ⟨u, _, hu⟩ := approximate_nat (Pi.single p 1)
  refine ⟨u, tendsto.mpr ⟨?_, ?_⟩⟩
  · rintro (_ | q)
    · simp [send_apply_of_ne]
    simp only [sub_apply, natCast_apply, send_apply_of_ne (show some q ≠ (none : Row) by simp),
      sub_zero]
    have hq := ((continuous_algebraMap ℚ_[q] (B K (some q))).tendsto _).comp (hu q)
    by_cases h : q = p
    · subst q
      simpa [Function.comp_def] using hq
    · rw [send_apply_of_ne (by simpa using h)]
      simpa [Function.comp_def, Pi.single_eq_of_ne h] using hq
  · filter_upwards [tendsto_snd.eventually (eventually_cofinite_ne (none : Row))] with nr h
    rw [sub_apply, send_apply_of_ne h, sub_zero, natCast_apply]
    exact natCast_mem _ _

lemma send_mul (x : B K r) (y : Ade K) : send r x * y = send r (x * y r) := by
  ext q : 1
  by_cases h : q = r
  · subst q; simp
  simp [send_apply_of_ne h]

lemma apply_send_sum (x : ∀ r, B K r) (s : Finset Row) (r : Row) :
    (∑ q ∈ s, send q (x q)) r = if r ∈ s then x r else 0 := by
  rw [sum_apply]
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem r h (fun _ _ e => send_apply_of_ne e.symm _), send_apply]
  · rename_i h
    exact Finset.sum_eq_zero fun _ hq => send_apply_of_ne (by rintro rfl; contradiction) _

lemma send_sum (x : Ade K) :
    Tendsto (fun s : Finset Row => ∑ r ∈ s, send r (x r)) atTop (𝓝 x) := by
  rw [tendsto]
  simp only [apply_send_sum]
  constructor
  · intro r
    exact tendsto_const_nhds.congr' ((eventually_finset_mem_atTop r).mono fun _ h => (ite_eq_left h).symm)
  · filter_upwards [tendsto_snd.eventually x.late] with sr h
    split
    · exact h
    · exact zero_mem _

private lemma closure_all (S : AddSubmonoid (Ade K))
    (hd : ∀ a, diag a ∈ S) (ha : ∀ x, send none x ∈ S) (x : Ade K) :
    x ∈ S.topologicalClosure := by
  refine S.isClosed_topologicalClosure.mem_of_tendsto (send_sum x)
    (Eventually.of_forall fun s => sum_mem (fun r _ => ?_))
  cases r with
  | none => exact S.le_topologicalClosure (ha _)
  | some p =>
    refine (B.dense K (some p)).induction_on (x (some p))
      (S.isClosed_topologicalClosure.preimage (continuous_send _)) (fun a => ?_)
    obtain ⟨u, hu⟩ := finite_limit (K := K) p
    have he := hu.mul_const (diag a)
    rw [send_mul, one_mul, diag_apply] at he
    refine S.isClosed_topologicalClosure.mem_of_tendsto he
      (Eventually.of_forall fun n => S.le_topologicalClosure ?_)
    rw [sub_mul, send_mul, sub_eq_add_neg, ← map_neg]
    exact add_mem (by simpa using hd ((u n : K) * a)) (ha _)

lemma strong (K : Type) [Field K] [NumberField K] :
    DenseRange (fun y : K × B K none => diag y.1 + send none y.2) := by
  let S : AddSubmonoid (Ade K) :=
    { carrier := Set.range (fun y : K × B K none => diag y.1 + send none y.2)
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b, by simp [add_add_add_comm]⟩ }
  exact closure_all S (fun a => ⟨(a,0), by simp⟩) (fun x => ⟨(0,x), by simp⟩)

-- If u tends to zero at every finite prime and grows without bound, then
-- 1 - 1 / (1 + u) tends to zero there and to one at the real place.
private lemma arch_limit (x : K) :
    ∃ c : ℕ → ℚ, Tendsto (fun n => (diag (c n • x)).ap)
      atTop (𝓝 (send none (B.diag none x)).ap) := by
  obtain ⟨u, htop, hu⟩ := approximate_nat 0
  refine ⟨fun n => 1 - (1 + (u n : ℚ))⁻¹, tendsto_pi_nhds.mpr ?_⟩
  rintro (_ | p) <;> simp only [diag_apply, B.diag_qsmul, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv, Rat.cast_add, Rat.cast_natCast]
  · rw [send_apply]
    have he : Tendsto (fun n => 1 + (u n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp htop)
    simpa using (he.inv_tendsto_atTop.const_sub 1).smul_const (B.diag none x)
  · rw [send_apply_of_ne (by simp)]
    have he : Tendsto (fun n => (u n : ℚ_[p])) atTop (𝓝 0) := by
      simpa using hu p
    simpa using (((he.const_add 1).inv₀ (by simp)).const_sub 1).smul_const (B.diag (some p) x)

lemma dense_ap : DenseRange (ap (K:=K)) := by
  intro x
  apply mem_closure_of_tendsto (f:=fun s : Finset Row => (∑ r ∈ s, send r (x r)).ap) (b:=atTop)
  · rw [tendsto_pi_nhds]
    simp only [apply_send_sum]
    intro r
    exact tendsto_const_nhds.congr' ((eventually_finset_mem_atTop r).mono fun _ h => (ite_eq_left h).symm)
  · exact Eventually.of_forall fun _ => ⟨_,rfl⟩

lemma weak (K : Type) [Field K] [NumberField K] :
    DenseRange (fun x : K => fun r => B.diag r x) := by
  intro z
  have hc : Continuous (ap (K:=K)) := continuous_pi (fun r => continuous_ap r)
  refine (dense_ap.comp (strong K) hc).induction_on z isClosed_closure ?_
  rintro ⟨x,y⟩
  change (diag x + send none y).ap ∈ _
  refine (B.dense K none).induction_on y
    (isClosed_closure.preimage (hc.comp (continuous_const.add (continuous_send _)))) (fun a => ?_)
  have e (u : Ade K) : (diag x + u).ap = (diag x).ap + u.ap := funext fun _ => add_apply ..
  rw [e]
  obtain ⟨c, hc⟩ := arch_limit a
  refine mem_closure_of_tendsto (hc.const_add _) (Eventually.of_forall fun n => ?_)
  rw [← e, ← map_add]
  exact ⟨_, funext fun _ => (diag_apply ..).symm⟩

private def wrap (K : Type) [Field K] [NumberField K] (x : ℝ) : Ade K :=
  send none (algebraMap _ _ x) - (⌊x⌋ : Ade K)

private lemma wrap_le (x : ℝ) (r : Row) : ‖wrap K x r‖ ≤ 1 := by
  cases r with
  | none =>
    rw [wrap, sub_apply, send_apply, intCast_apply, ← map_intCast (algebraMap ℝ (B K none)),
      ← map_sub, norm_algebraMap', Real.norm_eq_abs, ← Int.fract, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  | some p =>
    rw [wrap, sub_apply, send_apply_of_ne (by simp), zero_sub, norm_neg, intCast_apply]
    exact IsUltrametricDist.norm_intCast_le_one _ _

private lemma arch_cube (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ y, ∃ a, send none y - diag a ∈ s := by
  let c := {x : Ade K | ∀ r, x r ∈ Metric.closedBall 0 1}
  have hc : CompactSpace c := isCompact_iff_compactSpace.mp (compact_box _ (fun _ => isCompact_closedBall ..)
    (cofinite_row.mpr (Eventually.of_forall (by simp [Metric.mem_closedBall]))))
  let b := Module.finBasis ℚ K
  let f (x : Fin (Module.finrank ℚ K) → c) := ∑ i, (x i).val * diag (b i)
  refine ⟨_, isCompact_range (f:=f) (by unfold f; fun_prop), fun y => ?_⟩
  let z (i) : ℝ := (B.basis none b).repr y i
  refine ⟨∑ i, (⌊z i⌋ : K) * b i, fun i => ⟨wrap K (z i), fun _ =>
    mem_closedBall_zero_iff.mpr (wrap_le ..)⟩, ?_⟩
  have he : (∑ i, algebraMap ℝ (B K none) (z i) * B.diag none (b i)) = y := by
    simp_rw [← Algebra.smul_def, ← B.basis_apply]
    exact (B.basis none b).sum_repr y
  simp only [f, wrap, sub_mul, send_mul, diag_apply, Finset.sum_sub_distrib, ← map_sum, he]
  simp

open scoped Pointwise in
lemma cocompact (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (Ade K), IsCompact s ∧ ∀ x, ∃ a, x + diag a ∈ s := by
  obtain ⟨s,hs,ha⟩ := arch_cube K
  obtain ⟨u,hu,hn⟩ := exists_compact_mem_nhds (0 : Ade K)
  refine ⟨_, hu.add hs, fun x => ?_⟩
  have hx := ((continuous_const.sub continuous_id).tendsto x)
    (show u ∈ 𝓝 (x - x) by simpa)
  obtain ⟨⟨b,y⟩,he⟩ := (strong K).mem_nhds hx
  change x - (diag b + send none y) ∈ u at he
  obtain ⟨a,hy⟩ := ha y
  exact ⟨-(b+a), _, he, _, hy, by rw [map_neg, map_add]; abel_nf⟩
