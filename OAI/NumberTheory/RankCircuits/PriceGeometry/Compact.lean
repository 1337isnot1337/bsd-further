/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Limits

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

variable {I : Type*}

/-- When a site is available, collapse all legs to it. The collapsed value depends
only on the tensor and the absolute value. Only the active legs incur movement costs. -/
private lemma pointwise_limit {Ws : I → Finset S → ℝ}
    (u : Ultrafilter I) (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C)
    [Finite X] (L : Layout S X) (T : X → K) :
    ∃ c : ℝ, Tendsto (fun i => (ps i).real L T) u (𝓝 c) := by
  cases isEmpty_or_nonempty S
  · -- Without sites the layout separates at most one entry.
    cases isEmpty_or_nonempty X
    · have h : T = 0 := funext isEmptyElim
      exact ⟨0, by simp [h]⟩
    let x := Classical.arbitrary X
    have h : T = fun _ => T x := funext fun _ => congrArg T (L.separate isEmptyElim)
    rw [h]
    exact ⟨(logBot (v (T x))).unbotD 0, by simp [PriceCore.real, FlexPrice.val_const]⟩
  let a := Classical.arbitrary S
  let q i := QPrice.ofUnitPrice (ps i)
  let := Fintype.ofFinite X
  let c := (soft 0 (fun x => logBot (v (T x)))).unbotD 0
  have collapse (i) : (q i).real (Layout.atom a X) T = c := by
    simp [PriceCore.real, QPrice.val_atom, QPrice.width_singleton_na, c]
  choose C hC using fun x => hb x a
  let B := ∑ x ∈ L.finite_supp.toFinset, C x * Real.log (Nat.card (L.Leg x))
  have bound : ∀ᶠ i in u, |(q i).real L T - c| ≤ B := by
    filter_upwards [(eventually_all_finset L.finite_supp.toFinset).mpr
      (fun x _ => hC x)] with i hi
    have h := (q i).move L T id (fun _ => a)
    rw [Layout.map_id, Layout.map_const, collapse, show (q i).dist = _ from (ps i).unit_d] at h
    exact h.trans (Finset.sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_right (hi x hx) (Real.log_natCast_nonneg _))
  have lim := OAI.NumberTheory.BSD.RADCOM.TPM.lim_abs u
    (g := fun i => (q i).real L T - c) bound
  exact ⟨_, (lim.add_const c).congr fun _ => sub_add_cancel _ _⟩

theorem compact
    {Ws : I → Finset S → ℝ}
    (u : Ultrafilter I) (ps : ∀ i, Price (Ws i) v) (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C)
    : ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
          Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t)))
        ∧ (∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b)))
        ∧ (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by
  -- The pointwise limit theorem supplies the core laws and the binary bound.
  -- Conversion back to a price also covers zero limiting widths.
  obtain ⟨q, hq⟩ := QPrice.limit_of_pointwise
    (qs := fun i => QPrice.ofUnitPrice (ps i)) (f := u.toFilter) (pointwise_limit u ps hb)
  obtain ⟨i, _⟩ := (eventually_true (f := u.toFilter)).exists
  let p := q.toUnitPrice (ps i).ultra
  -- QPrice reads width from a shared binary label. On nonempty sets this
  -- recovers the original width, including the pair distances.
  have hw (s : Finset S) (hs : s.Nonempty) :
      Tendsto (fun j => Ws j s) u (𝓝 (q.width s)) :=
    (hq.width s).congr fun j => QPrice.ofPrice_width _ _ _ hs
  refine ⟨_, p, ?_, fun a b => hw {a, b} (by simp), hw⟩
  intro X _ L T
  by_cases hT : T = 0
  · simp [hT]
  simp only [PriceCore.val_eq_real _ _ hT]
  exact WithBot.continuous_coe.continuousAt.tendsto.comp (hq L T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
