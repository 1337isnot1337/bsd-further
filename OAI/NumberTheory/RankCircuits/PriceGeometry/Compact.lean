/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

variable {I : Type*}

lemma eventually_width_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    {s : Finset S} (hs : s.Nonempty) :
    ∃ C, ∀ᶠ i in l, Ws i s ≤ C := by
  let a := hs.choose
  choose C hC using fun x => hb a x
  refine ⟨∑ x ∈ s, C x, ?_⟩
  filter_upwards [eventually_all.mpr (fun x : s => hC x)] with i hi
  rw [← show (QPrice.ofUnitPrice (ps i)).width s = Ws i s from QPrice.ofPrice_width _ _ _ hs]
  refine ((QPrice.ofUnitPrice (ps i)).width_le_star a s).trans ?_
  rw [(ps i).unit_d, (ps i).d_self, zero_add]
  exact Finset.sum_le_sum fun x hx => hi ⟨x,hx⟩

lemma eventually_val_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    [Finite X] (L : Layout S X) (t : X → K) :
    ∃ C, ∀ᶠ i in l, (ps i).val L t ≤ C := by
  cases isEmpty_or_nonempty X
  · have : t = 0 := funext isEmptyElim
    exact ⟨⊥, Eventually.of_forall fun i => by simp [this]⟩
  cases isEmpty_or_nonempty S
  · let x := Classical.arbitrary X
    have : t = (fun _ => t x) := funext fun _ => congrArg t (L.separate isEmptyElim)
    rw [this]
    exact ⟨_, Eventually.of_forall fun i => ((ps i).val_const L _).le⟩
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun x => logBot (v (t x)))).bddAbove
  obtain ⟨C,hC⟩ := eventually_width_le l ps hb hs
  refine ⟨b + ↑(C * Real.log (Nat.card X)), ?_⟩
  filter_upwards [hC] with i hi
  exact ((ps i).val_le_of_entry_le hs (by simp [s]) (fun x => hb' ⟨x,rfl⟩)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
      (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))

private lemma hasLim {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {s : Set Y} (hs : IsCompact s)
    {u : Ultrafilter I} {f : I → Y} (h : ∀ᶠ i in u, f i ∈ s) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨a, _, ha⟩ := hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨a,ha⟩

/-- Pointwise convergence of tensor values gives convergence of widths on each
nonempty finite set of sites. The shared binary label measures the width times log 2. -/
private lemma tendsto_width_of_val {Ws : I → Finset S → ℝ} {l : Filter I}
    {ps : ∀ i, Price (Ws i) v} {p : Price W v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
      Tendsto (fun i => (ps i).val L t) l (𝓝 (p.val L t)))
    (s : Finset S) (hs : s.Nonempty) :
    Tendsto (fun i => Ws i s) l (𝓝 (W s)) := by
  have : Nonempty (↥s) := hs.to_subtype
  have hlabel := h (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K)
  have himage : Finset.univ.image (Subtype.val : s → S) = s := by
    ext
    simp
  have hmul : Tendsto (fun i => Ws i s * Real.log 2) l (𝓝 (W s * Real.log 2)) := by
    rw [WithBot.isEmbedding_coe.tendsto_nhds_iff]
    simpa [Function.comp_def, val_shared, himage, Nat.card_eq_fintype_card] using hlabel
  simpa only [mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] using
    hmul.div_const (Real.log 2)

theorem compact
    {Ws : I → Finset S → ℝ}
    (u : Ultrafilter I) (ps : ∀ i, Price (Ws i) v) (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C)
    : ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
          Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t)))
        ∧ (∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b)))
        ∧ (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by
  let f {X : Type} [Finite X] (L : Layout S X) (t : X → K) := limUnder u (fun i => (ps i).val L t)
  have hf {X : Type} [Finite X] (L : Layout S X) (t : X → K)
      : Tendsto (fun i => (ps i).val L t) u (𝓝 (f L t)) := by
    obtain ⟨_, hh⟩ := eventually_val_le u ps hb L t
    exact hasLim isCompact_Icc (hh.mono fun _ hi => ⟨bot_le, hi⟩)
  -- The field and absolute value stay fixed. Pass the core laws and a uniform
  -- binary bound to the limit. QPrice.toUnitPrice then gives the direct sum law
  -- even when the limiting width is zero.
  let q : QPrice S v true 1 :=
    {
      val := f
      val_eq_bot := by
        intro X _ L T
        constructor
        · intro hb
          funext x
          have h : logBot (v (T x)) ≤ f L T :=
            ge_of_tendsto (hf L T) (.of_forall fun j => (ps j).entry_le_val L T x)
          simpa [hb, logBot] using h
        · rintro rfl
          exact tendsto_nhds_unique_of_eventuallyEq (hf L 0) tendsto_const_nhds
            (.of_forall fun j => (ps j).val_eq_bot.mpr rfl)
      val_tmul L M T U :=
        tendsto_nhds_unique_of_eventuallyEq (hf _ _) ((hf L T).add (hf M U))
          (.of_forall fun j => (ps j).val_tmul L M T U)
      val_smul L c T :=
        tendsto_nhds_unique_of_eventuallyEq (hf _ _) ((hf L T).const_add _)
          (.of_forall fun j => (ps j).val_smul L c T)
      mono_kernel := by
        intro X Y _ _ L M T U g hg hv h
        exact le_of_tendsto_of_tendsto (hf M U) (hf L T)
          (.of_forall fun j => (ps j).mono_kernel hg hv h)
      binary s hs := by
        obtain ⟨C, hC⟩ := eventually_width_le u ps hb hs
        refine ⟨C * Real.log 2, ?_⟩
        intro X _ L hL T U
        apply le_of_tendsto_of_tendsto (hf L (T + U))
          (((hf L T).max (hf L U)).add tendsto_const_nhds)
        filter_upwards [hC] with i hi
        refine ((ps i).val_add_le hs hL T U).trans (add_le_add le_rfl ?_)
        exact WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi (Real.log_pos one_lt_two).le)
    }
  obtain ⟨i, _⟩ := (eventually_true (f := u.toFilter)).exists
  let p := q.toUnitPrice (ps i).ultra
  have hw := tendsto_width_of_val (ps := ps) (p := p) (l := u.toFilter) hf
  exact ⟨_, p, hf, fun a b => hw {a, b} (by simp), hw⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
