/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.RankCircuits.Place.Product

/-!
# Absolute summation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {f g : World → ℝ} {K L : Amb}

private lemma lift_psum_le_field (hf : WFinite f) [NumberField K] [NumberField L]
    (hK : Over K f) (h : K ≤ L) :
    psum (fun v : Place K => f (liftWorld v)) =
      psum (fun v : Place L => f (liftWorld v)) := by
  rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (hf.lift_cofinite hK)]
  exact congrArg psum (funext fun v => hK (by rw [place_liftWorld, ← restrict_place h,
    place_liftWorld]))

/-- Two fields of definition give the same sum after restriction from their compositum. -/
lemma asum_lift (hf : WFinite f) [NumberField K] (hK : Over K f) :
    asum f = psum (fun v : Place K => f (liftWorld v)) := by
  rw [asum, dite_eq_left hf]
  let L := hf.field.choose
  let : NumberField L := hf.field.choose_spec.1
  have hL : Over L f := hf.field.choose_spec.2
  exact (lift_psum_le_field hf hL (L := L ⊔ K) le_sup_left).trans
    (lift_psum_le_field hf hK le_sup_right).symm

lemma asum_spec (K : Amb) [NumberField K] (f : Place K → ℝ) (hf : ∀ᶠ v in cofinite, f v = 0) :
    asum (fun w ↦ f (place K w)) = psum f := by
  rw [asum_lift (.place hf) (over_place f)]
  simp only [place_liftWorld]

lemma asum_congr (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)

lemma asum_add (hf : WFinite f) (hg : WFinite g) :
    asum (fun w => f w + g w) = asum f + asum g := by
  obtain ⟨K, _, hx, hy⟩ := hf.field₂ hg
  have h : Over K (fun w => f w + g w) := fun _ _ e => congrArg₂ (· + ·) (hx e) (hy e)
  rw [asum_lift (hf.add hg) h, asum_lift hf hx, asum_lift hg hy]
  exact psum_add (hf.lift_cofinite hx) (hg.lift_cofinite hy)

lemma WFinite.neg (hf : WFinite f) : WFinite (fun w => -f w) := by
  obtain ⟨K, _, hK⟩ := hf.field
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg Neg.neg (hK h)⟩, ?_⟩
  filter_upwards [hf.fin] with p hp w
  rw [hp, neg_zero]

lemma asum_neg (f) : asum (fun w => -f w) = -asum f := by
  by_cases hf : WFinite f
  · obtain ⟨K, _, hK⟩ := hf.field
    have hn : Over K (fun w => -f w) := fun _ _ h => congrArg Neg.neg (hK h)
    rw [asum_lift hf.neg hn, asum_lift hf hK, psum, psum, finsum_neg_distrib, neg_div]
  · have hn : ¬ WFinite (fun w => -f w) := fun h => hf (by simpa using h.neg)
    simp [asum, hn, hf]

lemma asum_mono (hf : WFinite f) (hg : WFinite g) (h : ∀ w, f w ≤ g w) :
    asum f ≤ asum g := by
  obtain ⟨K, _, hx, hy⟩ := hf.field₂ hg
  rw [asum_lift hf hx, asum_lift hg hy]
  exact psum_mono (hf.lift_cofinite hx) (hg.lift_cofinite hy) fun _ => h _

lemma asum_wact (hf : WFinite f) (e : AutC) :
    asum (fun w => f (wact w e)) = asum f := by
  obtain ⟨K,_,hK⟩ := hf.field
  let i := (K.equivMap e.toRingHom.toRatAlgHom).toRingHom
  rw [asum_lift hf hK, ← psum_restrict i (hf.lift_cofinite hK),
    ← asum_spec _ _ (cofinite_restrict i (hf.lift_cofinite hK))]
  exact asum_congr fun w => hK ((place_wact w e).trans (place_liftWorld _).symm)

section Algebraic

lemma cofinite_v_le_one {x} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_le_one (⟨x,hK⟩ : K))

lemma asum_log_v {x} (hx : x ∈ alg) :
    WFinite (fun w => Real.log (w.v x)) ∧ asum (fun w => Real.log (w.v x)) = 0 := by
  obtain ⟨K, _, hK⟩ := exists_numberField hx
  let y : K := ⟨x, hK⟩
  rw [show (fun w : World => Real.log (w.v x)) = (fun w => Real.log ((place K w).abs y)) from
    funext fun w => congrArg Real.log (place_abs w y).symm]
  exact ⟨.place (cofinite_log y), (asum_spec K _ (cofinite_log y)).trans (psum_log y)⟩

end Algebraic

end OAI.NumberTheory.ShaFiniteness
