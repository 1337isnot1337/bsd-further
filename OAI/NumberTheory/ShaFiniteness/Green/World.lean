/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.ShaFiniteness.Green.Embeddings
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.ShaFiniteness.Green.Number
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Domain of summation and descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {K L : Amb} {α : Type*}

@[simp] lemma v_wact (w : World) (g : AutC) (x) : (wact w g).v x = w.v (g x) := by
  cases w <;> rfl

lemma place_surjective (K : Amb) [NumberField K] : Function.Surjective (place K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v|⟨p,v⟩)
  · obtain ⟨e,he⟩ := extend_pair K.val.toRingHom v
    exact ⟨.inf e, congrArg Place.arch (RingHom.ext he)⟩
  · obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e, congrArg (fun u => Place.fin ⟨p,u⟩) (RingHom.ext he)⟩

lemma place_abs (w : World) (x : K) :
    (place K w).abs x = w.v x := by cases w <;> rfl

lemma restrict_place (h : K ≤ L) (w : World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w) = place K w := by
  cases w <;> rfl

lemma place_wact (w : World) (g : AutC) :
    place K (wact w g) = restrictPlace (K.equivMap g.toRingHom.toRatAlgHom).toRingHom
      (place (K.map g.toRingHom.toRatAlgHom) w) := by
  cases w <;> rfl

lemma over_place (f : Place K → α) : Over K (fun w => f (place K w)) :=
  fun _ _ h => congrArg f h

lemma Over.mono {f : World → α} (hf : Over K f) (h : K ≤ L) : Over L f := by
  intro w w' he
  apply hf
  rw [← restrict_place h w, ← restrict_place h w', he]

/-- Predicate transport between cofinite places and cofinite primes. -/
lemma cofinite_place_iff [NumberField K] {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, P (place K (.fin e)) := by
  rw [cofinite_place, cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e => h _, fun h v => ?_⟩
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨e,he⟩ := extend_pair_Cp K.val.toRingHom v
  have hv : e.toRingHom.comp K.val.toRingHom = v := RingHom.ext he
  rw [← hv]
  exact h e

@[simp] lemma place_liftWorld [NumberField K] (v : Place K) :
    place K (liftWorld v) = v := by
  let : Nonempty World := ⟨.inf (RingEquiv.refl ℂ)⟩
  exact Classical.epsilon_spec (place_surjective K v)

lemma Over.lift_place [NumberField K] {f : World → α} (hf : Over K f) (w) :
    f (liftWorld (place K w)) = f w := hf (place_liftWorld _)

namespace WFinite

lemma place [NumberField K] {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    WFinite (fun w => f (place K w)) :=
  ⟨⟨K,inferInstance,over_place f⟩, cofinite_place_iff.mp hf⟩

variable {f g : World → ℝ}

lemma lift_cofinite (hf : WFinite f) [NumberField K] (hK : Over K f) :
    ∀ᶠ v : Place K in cofinite, f (liftWorld v) = 0 := by
  rw [cofinite_place_iff]
  simp_rw [hK.lift_place]
  exact hf.fin

lemma field₂ (hf : WFinite f) (hg : WFinite g) :
    ∃ K : Amb, NumberField K ∧ Over K f ∧ Over K g := by
  obtain ⟨K,_,hK⟩ := hf.field
  obtain ⟨L,_,hL⟩ := hg.field
  exact ⟨K ⊔ L,inferInstance,hK.mono le_sup_left,hL.mono le_sup_right⟩

lemma add (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w + g w) := by
  obtain ⟨K, _, hx, hy⟩ := hf.field₂ hg
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg₂ (· + ·) (hx h) (hy h)⟩, ?_⟩
  filter_upwards [hf.fin, hg.fin] with p hf hg e
  rw [hf, hg, add_zero]

end WFinite

end OAI.NumberTheory.ShaFiniteness
