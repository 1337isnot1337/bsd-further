/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ShaFiniteness.Green.Local
public import OAI.NumberTheory.ShaFiniteness.Green.Asum

/-!
# Canonical height and its properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

open Real

lemma cofinite_good (E : Geo) : ∀ᶠ p in cofinite, E.Good p := by
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    ((Set.finite_Iic (5+(4*E.a^3+27*E.b^2).natAbs)).eventually_cofinite_notMem)] with p hp
  change ¬ p.val ≤ _ at hp
  exact ⟨by omega,fun h => by have := Int.natAbs_le_of_dvd_ne_zero h E.disc; omega⟩

/-- The slack depends only on whether the place lies over a good finite prime. -/
lemma over_slack (E : Geo) {K : Amb} : Over K E.slack := by
  let good : Place K → Prop
    | .arch _ => False
    | .fin v => E.Good v.1
  have standard (w : World) : E.StandardAt w = good (place K w) := by
    cases w <;> rfl
  intro w w' h
  unfold Geo.slack
  rw [standard, h, ← standard]

lemma WFinite.log_slack (E : Geo) : WFinite (fun w => log (E.slack w)) := by
  refine ⟨⟨⊥, inferInstance, fun _ _ h => congrArg log (over_slack E h)⟩, ?_⟩
  filter_upwards [cofinite_good E] with p hp e
  rw [E.slack_good e hp,log_one]

variable {E : Geo} {P Q : Pt}

lemma cofinite_green (h : P ∈ Algebraic E) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, green E (.fin e) P = 1 := by
  filter_upwards [cofinite_good E, cofinite_v_le_one (mem_defined.mp h).1] with p hp h' e
  cash only [green_xy E (.fin e) P, E.slack_good e hp, h' e]

lemma WFinite.log_green (h : P ∈ Algebraic E) :
    WFinite (fun w => log (green E w P)) := by
  obtain ⟨K,_,hK⟩ := exists_defined h
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg log (over_green hK h)⟩, ?_⟩
  filter_upwards [cofinite_green h] with p hp e
  rw [hp e, log_one]

lemma height_parallelogram (hp : P ∈ Algebraic E) (hq : Q ∈ Algebraic E) :
    height E (P+Q) + height E (P-Q) = 2 * (height E P + height E Q) := by
  unfold height
  obtain ⟨hv, hz⟩ := asum_log_v (chord_mem E hp hq)
  have hs := (WFinite.log_green hp).add (.log_green hq)
  have h := asum_congr (fun w => log_green_chord E w P Q)
  -- Every summand factors through a number field and has finite support there.
  simp only [two_mul] at h
  rw [asum_add (.log_green ((Algebraic E).add_mem hp hq))
    (.log_green ((Algebraic E).sub_mem hp hq)), asum_add hv (hs.add hs),
    asum_add hs hs, asum_add (.log_green hp) (.log_green hq), hz] at h
  linarith

lemma quadratic_height (E : Geo) : Quadratic (fun P : Algebraic E => height E P) :=
  fun x y => height_parallelogram x.property y.property

lemma height_nonneg (hp : P ∈ Algebraic E) : 0 ≤ height E P := by
  have hq : Quadratic (fun P : Algebraic E => -height E P) :=
    fun x y => by linarith [quadratic_height E x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [height, neg_neg]
    exact asum_mono (.log_green x.property) (.log_slack E) fun _ =>
      log_le_log (green_pos ..) (green_le ..)) ⟨P,hp⟩

lemma height_auto (g : AutC) (hp : P ∈ Algebraic E) :
    height E (E.auto g P) = height E P := by
  unfold height
  simp_rw [← green_wact]
  rw [asum_wact (.log_green hp) g]

end OAI.NumberTheory.ShaFiniteness
