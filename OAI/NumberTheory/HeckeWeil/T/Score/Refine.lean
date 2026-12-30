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

On each marginal cell of the original tensor power, the selector words
agree up to permutation. Sorting them at the sites that read the selector
factors off an independent product of GHZ tensors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.HeckeWeil.T.Price

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] {C : Tariff K}
  (P : Price E C) {X Y : Type} [Finite X] [Finite Y]

/-- Compare the scores on each marginal cell of the first factor.
Every joint marginal cell projects into one such cell. -/
private lemma eq_of_first_cuts {V : View E X} {W : View E Y} {s t}
    (hs : (V.prod W).Score s) (ht : V.Score t) {T : X × Y → K} {U : X → K}
    (h : ∀ n : ℕ, ∀ m : Marginal V n,
      P.score ((V.prod W).pow n) (tsumScore s n)
          (({z | Prod.fst ∘ z ∈ m.cell} : Set (Fin n → X × Y)).indicator (tpow T n)) =
        P.score (V.pow n) (tsumScore t n) (m.cut U)) :
    P.score (V.prod W) s T = P.score V t U := by
  apply le_antisymm
  · refine P.le_of_cuts hs fun n hn q => ?_
    let m := marginal V (Prod.fst ∘ q.rep)
    have proj : q.cell ⊆ {z | Prod.fst ∘ z ∈ m.cell} := by
      intro z hz
      change marginal V (Prod.fst ∘ z) = m
      apply Marginal.eq_iff.mpr
      intro a
      obtain ⟨e, r⟩ := Marginal.same hz a
      exact ⟨e, fun i => (r i).1⟩
    rw [Marginal.cut, ← P.sc_mono (q.mono hs (tpow T n))]
    refine le_trans ?_ ((h n m).le.trans ?_)
    · rw [← Set.inter_eq_left.mpr proj, ← Set.indicator_indicator]
      exact P.sc_box q.box _ _
    rw [Marginal.cut, P.sc_mono (m.mono ht (tpow U n))]
    exact P.cut_le hn ht m _
  refine P.le_of_cuts ht fun n _ m => ?_
  rw [Marginal.cut, ← P.sc_mono (m.mono ht (tpow U n))]
  refine (h n m).ge.trans ?_
  have box := m.box.pull (W := (V.prod W).pow n) (f := fun z => Prod.fst ∘ z)
    (fun _ _ _ r i => (r i).1)
  refine (P.sc_box box (tsumScore s n) (tpow T n)).trans_eq ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using!
    P.sc_pi (V := fun _ : Fin n => V.prod W) (fun _ => hs) (fun _ => T)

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
  refine P.eq_of_first_cuts h₁ h₂ fun n m => ?_
  let b := f ∘ m.rep
  -- Choose the permutation from the selector word alone. Related inputs
  -- at any site in u must use the same permutation.
  let sorts (c : Fin n → Bool) := ∃ e : Equiv.Perm (Fin n), ∀ i, b (e i) = c i
  have sortable (x : m.cell) : sorts (f ∘ x.val) := by
    obtain ⟨e, r⟩ := Marginal.same x.property a
    exact ⟨e, fun i => (hf a ha (r i)).symm⟩
  choose σ hσ using fun c : {c // sorts c} => c.property
  let e (x : m.cell) := σ ⟨f ∘ x.val, sortable x⟩
  have he (x : m.cell) (i) : b (e x i) = f (x.val i) := hσ _ _
  let M := m.cut T
  have eq : P.score ((V.pow n).prod (W.pow n))
      (fun p => tsumScore s n p.1 + ∑ i, t (b i) (p.2 i))
      (tmul M (tpi (fun i => U (b i)))) =
      P.score (V.pow n) (tsumScore (fun x => s x + r (f x)) n) M := by
    erw [P.sc_prod (hs.pow n) (View.Score.pi fun i => ht (b i)),
      P.sc_pi (fun i => ht (b i)), P.sc_mono (m.mono hs _), P.sc_mono (m.mono h₂ _)]
    simp [W, hr, WithBot.coe_sum, Marginal.mark, tsumScore, Finset.sum_add_distrib, b, add_assoc]
  refine Eq.trans ?_ eq
  let l (p : m.cell × (Fin n → Y)) (i) := (p.1.val i, p.2 (e p.1 i))
  let d (p : m.cell × (Fin n → Y)) := (p.1.val, p.2)
  have sep {D : Type} {L : View E D} (h : L.Separates) : (L.pow n).Separates :=
    fun _ _ H => funext fun i => h fun j => H j i
  refine P.sc_match_sep (sep (hv.prod hw)) ((sep hv).prod (sep hw)) l d ?_ ?_ ?_ ?_ ?_
  · rintro j ⟨x, y⟩ ⟨x', y'⟩
    change (∀ i, V.rel j (x.val i) (x'.val i) ∧ (j ∈ u → y (e x i) = y' (e x' i))) ↔
      (∀ i, V.rel j (x.val i) (x'.val i)) ∧ ∀ i, j ∈ u → y i = y' i
    rw [forall_and]
    refine and_congr_right fun h => ?_
    by_cases hj : j ∈ u
    · have same : f ∘ x.val = f ∘ x'.val := funext fun i => hf j hj (h i)
      have h' : e x = e x' := congrArg σ (Subtype.ext same)
      simp only [h', hj, forall_const]
      exact ⟨fun h i => by simpa using h ((e x').symm i), fun h _ => h _⟩
    simp [hj]
  · intro x hx
    let z : m.cell := ⟨Prod.fst ∘ x, (Set.indicator_apply_ne_zero.mp hx).1⟩
    exact ⟨(z, fun i => (x ((e z).symm i)).2), funext fun i => by simp [l, z]⟩
  · rintro ⟨x, y⟩ h
    exact ⟨(⟨x, (Set.indicator_apply_ne_zero.mp (left_ne_zero_of_mul h)).1⟩, y), rfl⟩
  · rintro ⟨x, y⟩
    simp only [l, d, tsumScore, Finset.sum_add_distrib]
    exact congrArg _ (Fintype.sum_equiv (e x) _ _ fun i => by rw [he])
  · rintro ⟨x, y⟩
    have h : l (x, y) ∈ {z | Prod.fst ∘ z ∈ m.cell} := x.property
    rw [Set.indicator_of_mem h]
    have hx : M x.val = tpow T n x.val := Set.indicator_of_mem x.property _
    simp only [tmul, tpow, tpi_apply, Finset.prod_mul_distrib, l, d, hx]
    exact congrArg _ (Fintype.prod_equiv (e x) _ _ fun i => by rw [he])

end OAI.NumberTheory.HeckeWeil.T.Price
