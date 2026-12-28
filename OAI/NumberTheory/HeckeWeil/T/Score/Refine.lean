/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Score.Direct
import OAI.NumberTheory.HeckeWeil.T.Generator

/-!
# Refinement of a shared selector

If a symbol is readable at a subset of sites, replace it by a weighted
family of copies on those sites alone. This adds exactly the price of
the corresponding GHZ to the score *of that symbol*, even in the
presence of sites that do not see the symbol.

In a fixed type of a large power the selector can be sorted at all its
sites. This factors off an independent product of GHZ tensors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.HeckeWeil.T.Price

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] {C : Tariff K}
  (P : Price E C) {X Y : Type} [Finite X] [Finite Y]

private def layer {n : ℕ} (f : X → Bool) (B : Counts Bool n) (T : X → K) :=
  {x : Fin n → X | wordType (f ∘ x) = B}.indicator (tpow T n)

private lemma lift_layers {V : View E X} {W : View E Y} {s t}
    (hs : V.Score s) (ht : W.Score t) {T : X → K} {U : Y → K}
    (f : X → Bool) {g : Y → Bool} {a} (hg : W.Has a g)
    (h : ∀ n : ℕ, ∀ B : Counts Bool n,
      P.score (V.pow n) (tsumScore s n) (layer f B T) ≤
      P.score (W.pow n) (tsumScore t n) (layer g B U)) :
    P.score V s T ≤ P.score W t U := by
  obtain ⟨u, hu, hv⟩ := finite_cover V.fin
  have H := P.fold hu
  apply le_of_counts Bool (C.pad u)
  intro n
  have e : ∑ B : Counts Bool n, layer f B T = tpow T n :=
    sum_bucket (fun x => wordType (f ∘ x)) _
  have p := P.sc_fold H ((V.supp_pow n).trans hv) (hs.pow n)
    (fun B : Counts Bool n => layer f B T)
  erw [e, P.sc_pi (V := fun _ : Fin n => V) (fun _ => hs) (fun _ => T),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at p
  refine p.trans (Light.bound ?_ H.nonneg fun B => (h n B).trans ?_)
  · simp [Light, Nat.card_eq_fintype_card]
  have hb : Box (W.pow n) {x | wordType (g ∘ x) = B} := by
    intro x hx
    obtain ⟨y, hy, r⟩ := hx a
    exact (congrArg wordType (show g ∘ x = g ∘ y from funext fun i => hg (r i))).trans hy
  refine (P.sc_box hb (tsumScore t n) (tpow U n)).trans_eq ?_
  erw [P.sc_pi (V := fun _ : Fin n => W) (fun _ => ht) (fun _ => U),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma sc_refine {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    {u : Finset E} (hu : u.Nonempty) {f : X → Bool} (hf : ∀ a ∈ u, V.Has a f)
    (T : X → K) (U : Bool → Y → K) (t : Bool → Y → ℝ) (r : Bool → ℝ)
    (hr : ∀ b, P.score (ghzView u Y) (t b) (U b) = ↑(r b)) :
    P.score (V.prod (ghzView u Y)) (fun p => s p.1 + t (f p.1) p.2)
      (fun p => T p.1 * U (f p.1) p.2) =
    P.score V (fun x => s x + r (f x)) T := by
  obtain ⟨a, ha⟩ := hu
  let W := ghzView u Y
  have hw : W.Separates := fun _ _ h => h a ha
  have ht (b) : W.Score (t b) := .site a fun _ _ h => congrArg (t b) (h ha)
  have h₁ : (V.prod W).Score (fun p => s p.1 + t (f p.1) p.2) :=
    .add (hs.comap Prod.fst le_sup_left) (.site a fun _ _ h => congrArg₂ t (hf a ha h.1) (h.2 ha))
  have h₂ : V.Score (fun x => s x + r (f x)) :=
    .add hs (.site a fun _ _ h => congrArg r (hf a ha h))
  suffices hh : ∀ n : ℕ, ∀ B : Counts Bool n,
      P.score ((V.prod W).pow n) (tsumScore (fun p => s p.1 + t (f p.1) p.2) n)
        (layer (f ∘ Prod.fst) B (fun p => T p.1 * U (f p.1) p.2)) =
      P.score (V.pow n) (tsumScore (fun x => s x + r (f x)) n) (layer f B T) from
    le_antisymm (P.lift_layers h₁ h₂ _ (hf a ha) fun n B => (hh n B).le)
      (P.lift_layers h₂ h₁ _ (a := a) (g := f ∘ Prod.fst)
        (fun _ _ h => hf a ha h.1) fun n B => (hh n B).ge)
  intro n B
  by_cases hb : ∃ b : Fin n → Bool, wordType b = B
  swap
  · push Not at hb
    simp [layer, hb]; exact (P.sc_zero ..).trans (P.sc_zero ..).symm
  obtain ⟨b, rfl⟩ := hb
  let A := {c : Fin n → Bool // wordType c = wordType b}
  choose σ hσ using fun c : A => perm_of_wordType_eq c.property
  let Z := {x : Fin n → X // wordType (f ∘ x) = wordType b}
  let e (x : Z) := σ ⟨f ∘ x.val, x.property⟩
  have he (x : Z) (i) : b (e x i) = f (x.val i) := hσ _ _
  let M := layer f (wordType b) T
  have eq : P.score ((V.pow n).prod (W.pow n))
      (fun p => tsumScore s n p.1 + ∑ i, t (b i) (p.2 i))
      (tmul M (tpi (fun i => U (b i)))) =
      P.score (V.pow n) (tsumScore (fun x => s x + r (f x)) n) M := by
    erw [P.sc_prod (hs.pow n) (View.Score.pi fun i => ht (b i)),
      P.sc_pi (fun i => ht (b i)), P.sc_shift (h₂.pow n) (hs.pow n) M
        (c := ∑ i, r (b i)) (by
          intro x hx
          have hx' : wordType (f ∘ x) = wordType b := by
            by_contra hn
            simp [M, layer, hn] at hx
          simp only [Finset.sum_add_distrib]
          exact congrArg _ (Fintype.sum_equiv (e ⟨x, hx'⟩) _ _ fun i =>
            congrArg r (he ⟨x, hx'⟩ i).symm))]
    simp [W, hr, WithBot.coe_sum]
  refine Eq.trans ?_ eq
  let l (p : Z × (Fin n → Y)) (i) := (p.1.val i, p.2 (e p.1 i))
  let d (p : Z × (Fin n → Y)) := (p.1.val, p.2)
  have sep {D : Type} {L : View E D} (h : L.Separates) : (L.pow n).Separates :=
    fun _ _ H => funext fun i => h fun j => H j i
  refine P.sc_match_sep (sep (hv.prod hw)) ((sep hv).prod (sep hw)) l d ?_ ?_ ?_ ?_ ?_
  · rintro j ⟨x, y⟩ ⟨x', y'⟩
    change (∀ i, V.rel j (x.val i) (x'.val i) ∧ (j ∈ u → y (e x i) = y' (e x' i))) ↔
      (∀ i, V.rel j (x.val i) (x'.val i)) ∧ ∀ i, j ∈ u → y i = y' i
    rw [forall_and]
    refine and_congr_right fun h => ?_
    by_cases hj : j ∈ u
    · have h' : e x = e x' := congrArg σ (Subtype.ext (funext fun i => hf j hj (h i)))
      simp only [h', hj, forall_const]
      exact ⟨fun h i => by simpa using h ((e x').symm i), fun h _ => h _⟩
    simp [hj]
  · intro x hx
    have H : wordType (f ∘ (Prod.fst ∘ x)) = wordType b :=
      (Set.indicator_apply_ne_zero.mp hx).1
    let z : Z := ⟨_, H⟩
    exact ⟨(z, fun i => (x ((e z).symm i)).2), funext fun i => by simp [l, z]⟩
  · rintro ⟨x, y⟩ h
    exact ⟨(⟨x, (Set.indicator_apply_ne_zero.mp (left_ne_zero_of_mul h)).1⟩, y), rfl⟩
  · rintro ⟨x, y⟩
    simp only [l, d, tsumScore, Finset.sum_add_distrib]
    exact congrArg _ (Fintype.sum_equiv (e x) _ _ fun i => by rw [he])
  · rintro ⟨x, y⟩
    have h : l (x, y) ∈ {w | wordType ((f ∘ Prod.fst) ∘ w) = wordType b} := x.property
    rw [layer, Set.indicator_of_mem h]
    have hx : M x.val = tpow T n x.val := by simp [M, layer]
    simp only [tmul, tpow, tpi_apply, Finset.prod_mul_distrib, l, d, hx]
    exact congrArg _ (Fintype.prod_equiv (e x) _ _ fun i => by rw [he])

end OAI.NumberTheory.HeckeWeil.T.Price
