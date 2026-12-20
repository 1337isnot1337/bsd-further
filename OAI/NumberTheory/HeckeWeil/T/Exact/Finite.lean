/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Core.Direct
public import OAI.NumberTheory.HeckeWeil.T.Exact.Anchor

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T.Anchor

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology Finset
open scoped Classical

variable
  {E K X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]
  [NumberField K] [Finite X]
variable {H : ExactPrice E K} {L : Layout E X} {T : X → K}
variable {t : ℝ} {ht : 0 < t} {v : Place K} {k : Coeff v}

/-- A decomposition of the tensor with a budget for adding up the pieces. -/
def Bid (H : ExactPrice E K) (k : Coeff v) (ht : 0 < t) (L : Layout E X) (T : X → K) (b : ℝ)
    : Prop :=
  ∃ (s : Finset E),
    s.Nonempty ∧ L.supp ⊆ s
      ∧ ∃ (I : Type) (_ : Fintype I) (U : I → X → K),
        (∑ i, U i) = T
          ∧ ∀ i,
            H.val L (U i) + (k.tariff ht).mass (k.emb ∘ U i)
              ≤ ↑(H.real L T + b
                - ((Tariff.cold K).pad s + ((k.tariff ht).c + (k.tariff ht).c))
                  * Real.log (Nat.card I))

local notation "C" => k.tariff ht

/-- In the tensor power, keep the terms of sufficiently small exact price.
The remaining terms have small local mass. -/
lemma Bid.approx {b : ℝ} (h : Bid H k ht L T b) (δ : ℝ) (n : ℕ) :
    ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
      (C).mass (k.emb ∘ (tpow T n - Z)) ≤ ↑(n * (b + δ)) := by
  obtain ⟨s, hs, hL, I, inst, U, he, hu⟩ := h
  let J := Fin n → I
  let V : J → (Fin n → X) → K := word U
  let A := n * (H.real L T - δ) - (Tariff.cold K).pad s * Real.log (Nat.card J)
  let B := n * (b + δ) - ((C).c + (C).c) * Real.log (Nat.card J)
  have sumV : tpow T n = ∑ j, V j := by
    rw [← he]
    exact sum_word U n
  have costs (j : J) :
      H.val (L.pow n) (V j) + (C).mass (k.emb ∘ V j) ≤ ↑(A + B) := by
    have eq : k.emb ∘ V j = tpi (fun i => k.emb ∘ U (j i)) := by
      ext; simp [V, word]
    have val : H.val (L.pow n) (V j) = ∑ i, H.val L (U (j i)) :=
      H.rules.val_tpi (fun _ => L) _
    rw [eq, (C).mass_pi, val, ← sum_add_distrib]
    refine (sum_le_sum fun i _ => hu (j i)).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, ← WithBot.coe_nsmul, nsmul_eq_mul]
    congr 1
    unfold A B J
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]
    ring
  let cheap (j : J) := H.val (L.pow n) (V j) ≤ ↑A
  let W (j : J) := if cheap j then V j else 0
  have hsupp : (L.pow n).supp ⊆ s := fun _ hx => hL (L.supp_pow n hx)
  refine ⟨∑ j, W j, ?_, ?_⟩
  · refine ((H.fold hs).crude.bound hsupp W (c := ↑A) fun j => ?_).trans_eq ?_
    · unfold W
      split
      · assumption
      · exact (H.val_eq_bot.mpr rfl).le.trans bot_le
    · rw [← WithBot.coe_add, sub_add_cancel]
  · have eq : k.emb ∘ (tpow T n - ∑ j, W j) = ∑ j, k.emb ∘ (V j - W j) := by
      rw [sumV, ← sum_sub_distrib]
      ext x; simp
    rw [eq]
    refine ((C).mass_sum _).trans ((OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card
      (add_nonneg (C).c_nonneg (C).c_nonneg) (x := ↑B) fun j => ?_).trans_eq ?_)
    · by_cases hc : cheap j
      · rw [show W j = V j from ite_eq_left hc, sub_self,
          show k.emb ∘ (0 : (Fin n → X) → K) = 0 by ext; simp, (C).mass_zero]
        exact bot_le
      rw [show W j = 0 from ite_eq_right hc, sub_zero]
      apply le_of_not_gt
      intro bad
      have hh := costs j
      rw [WithBot.coe_add] at hh
      exact (WithBot.add_lt_add_left (show (↑A : WithBot ℝ) ≠ ⊥ by simp) bad).not_ge
        ((add_le_add (le_of_not_ge hc) le_rfl).trans hh)
    · rw [← WithBot.coe_add, ← Nat.card_eq_fintype_card, sub_add_cancel]

/-- The height obstruction applies directly to a finite family of bids. -/
lemma balance (h : Anchor H) (k : ∀ v : Place K, Coeff v) (ht : 0 < t)
    (L : Layout E X) (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (b : Place K → ℝ) (hb : ∀ v ∈ s, Bid H (k v) ht L T (b v)) :
    0 ≤ ∑ v ∈ s, v.weight * b v := by
  let f (δ : ℝ) := ∑ v ∈ s, v.weight * (b v + δ)
  have cf : Continuous f := by unfold f; fun_prop
  suffices hf : 0 ≤ f 0 by simpa [f] using hf
  apply ge_of_tendsto ((cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact h.height k ht L nz hi s hs (fun v => b v + δ) (show 0 < δ from hδ)
    (Eventually.frequently (Eventually.of_forall fun n v hv => (hb v hv).approx δ n))

end OAI.NumberTheory.HeckeWeil.T.Anchor
