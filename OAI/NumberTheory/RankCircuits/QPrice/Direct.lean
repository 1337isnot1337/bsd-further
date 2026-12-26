/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.QPrice.Block
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

variable {s : Finset S} {X I : Type} [Finite X] [Fintype I] {n : ℕ}

open Filter in
open scoped Classical in
/-- At degree `m²` there are eventually at most `2^m` types, so an error linear
in `m` cannot cover a strict gap in the original prices. -/
private lemma le_of_types (I : Type) [Fintype I] (c : ℝ) {x y : WithBot ℝ}
    (h : ∀ m n : ℕ, Fintype.card (I → Fin (n + 1)) ≤ 2 ^ m →
      n • x ≤ n • y + ↑(m * c)) : x ≤ y := by
  by_contra! hyx
  obtain ⟨z, hz, hx⟩ := WithBot.lt_iff_exists_coe_btwn.mp hyx
  obtain ⟨x, rfl, hx⟩ := WithBot.lt_iff_exists_coe.mp hx
  rw [WithBot.coe_lt_coe] at hx
  obtain ⟨m, hm, ht⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max 0 (c / (x - z))))).and
    (eventually_poly_le (2 * Fintype.card I) zero_lt_one)).exists
  rw [one_mul, Real.rpow_natCast, pow_mul] at ht
  have size : Fintype.card (I → Fin (m ^ 2 + 1)) ≤ 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hs : m ^ 2 + 1 ≤ (m + 1) ^ 2 := by rw [add_sq, one_pow]; omega
    refine (Nat.pow_le_pow_left hs _).trans ?_
    exact_mod_cast ht
  have bound := (h m _ size).trans (add_le_add (nsmul_le_nsmul_right hz.le _) le_rfl)
  rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add,
    WithBot.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at bound
  obtain ⟨hm₀, hmc⟩ := max_lt_iff.mp hm
  nlinarith only [bound, mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr hx)).mp hmc) hm₀]

omit [Fintype I] in
/-- After `m` binary additions along each branch, the price increases by at most `m * c`. -/
private lemma sum_le {L : Layout S X} {c : ℝ}
    (h : ∀ t u, p.val L (t + u) ≤ max (p.val L t) (p.val L u) + ↑c)
    {m : ℕ} {A : Finset I} (hA : A.card ≤ 2 ^ m)
    (t : I → X → K) {b : WithBot ℝ} (ht : ∀ i, p.val L (t i) ≤ b) :
    p.val L (∑ i ∈ A, t i) ≤ b + ↑(m * c) := by
  classical
  induction m generalizing A with
  | zero =>
    rw [pow_zero] at hA
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · simp [Finset.card_eq_zero.mp he]
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ m ih =>
    obtain ⟨B, _, hB, eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2 ^ m) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      ← add_assoc]
    apply (h _ _).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))

omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

omit [Finite X] [Fintype I] in
private lemma word_copy (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}

-- Total soft budget for words of type a.
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)

open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _

omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

-- One representative plus a shared label produces the sum of a type.
-- For a direct sum, the labeled representative can also be recovered.
private lemma type_bounds {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) (a : I → Fin (n + 1)) :
    let z := p.val (L.pow n) (∑ g : Fiber a, word T g.val)
    let b := pot p (p.width s) L T a
    z ≤ b ∧ (IsBlock s L T → b ≤ z) := by
  dsimp only
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · simp [pot]
  let f := Classical.choice hn
  have copies (g : Fiber a) := word_copy L T (f.property.trans g.property.symm)
  have eq (g : Fiber a) :
      p.val (L.pow n) (word T g.val) = p.val (L.pow n) (word T f.val) := by
    obtain ⟨e, he, h⟩ := copies g
    exact (p.val_equiv e he (fun x => (h x).symm)).symm
  rw [pot, funext eq, soft_const]
  have b := p.val_copies (T := fun g : Fiber a => word T g.val) hs
    ((L.supp_pow n).trans hL) (word T f.val) copies
  exact ⟨b.1, fun hb => b.2 (fun site h i j x y r hx hy =>
    Subtype.ext (word_block hb n site h i.val j.val x y r hx hy))⟩

lemma fold {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : I → X → K) :
    p.val L (∑ i, T i) ≤ soft (p.width s) (fun i => p.val L (T i)) := by
  classical
  obtain ⟨c, binary⟩ := p.binary s hs
  refine le_of_types I c fun m n size => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  refine sum_le p (binary (L.pow n) ((L.supp_pow n).trans hL))
    (A := Finset.univ) (m := m) (by simpa using size) _ fun a => ?_
  exact (type_bounds p hs hL T a).1.trans (le_soft (p.width_nonneg s) _ a)

lemma direct {L : Layout S X} {T : I → X → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    p.val L (∑ i, T i) = soft (p.width s) (fun i => p.val L (T i)) := by
  apply le_antisymm (p.fold hs hL T)
  classical
  have hw := p.width_nonneg s
  refine le_of_types I (p.width s * Real.log 2) fun m n size => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  refine le_trans (soft_le_add_log_card hw ?_) (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  · intro a
    exact ((type_bounds p hs hL T a).2 hb).trans
      (p.val_block_subtype hs (word_block hb n) (fun g => wordType g = a))
  · rw [mul_left_comm (m : ℝ), ← Real.log_pow]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by exact_mod_cast size)) hw

end OAI.NumberTheory.RankCircuits.QPrice
