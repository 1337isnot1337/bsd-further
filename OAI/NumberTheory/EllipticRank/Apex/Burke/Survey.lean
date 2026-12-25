/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Geom
public import OAI.NumberTheory.EllipticRank.Apex.Register

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Finset

variable {σ I : Type} [Fintype I]

namespace Parts

/-- Adding k at i identifies compositions of d - k with those of d having at least k at i. -/
theorem add_count {d k : ℕ} (i : I) (h : k ≤ d) :
    Fintype.card (Parts I (d - k)) = #{p : Parts I d | k ≤ p i} := by
  let extra (j : I) := if i = j then k else 0
  have total : ∑ j, extra j = k := by simp [extra]
  let f (p : Parts I (d - k)) : Parts I d :=
    ⟨p.val + extra, by simp [sum_add_distrib, p.total, total, h]⟩
  have hi : Function.Injective f := fun _ _ e =>
    Parts.ext (add_right_cancel (congrArg Parts.val e))
  rw [← card_univ, ← card_image_of_injective _ hi]
  apply congrArg Finset.card
  ext p
  simp only [mem_image, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨q, rfl⟩
    simp [f, extra]
  · intro hp
    have le : extra ≤ p.val := by
      intro j
      by_cases e : i = j
      · simpa [extra, ← e] using hp
      · simp [extra, e]
    let q j := p j - extra j
    have eq (j) : q j + extra j = p j := Nat.sub_add_cancel (le j)
    have sum : (∑ j, q j) + k = d := by
      rw [← total, ← sum_add_distrib, ← p.total]
      exact sum_congr rfl fun j _ => eq j
    exact ⟨⟨q, by omega⟩, Parts.ext (funext eq)⟩

variable [Nonempty I]

theorem ratio_le {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : Fintype.card I * a ≤ d+1) :
    Burke.ratio a * Fintype.card (Parts I (d+1)) ≤ (Fintype.card (Parts I d) : ℝ) := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have e : (d+1)*Fintype.card (Parts I (d+1)) = (N+d)*Fintype.card (Parts I d) := by
    rw [card,card]
    change (d+1)*(N+(d+1)-1).choose _ = _
    have h := Nat.add_one_mul_choose_eq (N+d-1) d
    rw [show N+d-1+1 = N+d by omega] at h
    simpa [←add_assoc,mul_comm,N] using h.symm
  have r : ratio a ≤ (d+1)/(N+d:ℝ) := by cash unfold [ratio,N]
  refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact_mod_cast e.le

/--
For k below the cutoff, distribute the geometric mass at k among
compositions with at least k at i. Each composition receives at most
its uniform mass in total.
-/
private theorem geom_weights (i : I) {a : ℝ} {N d : ℕ} (ha : 0 ≤ a)
    (hd : Fintype.card I * a + N ≤ d) :
    ∃ w : ℕ → Parts I d → ℝ,
      (∀ k < N, ∀ p, 0 ≤ w k p) ∧
      (∀ k p, w k p ≠ 0 → k ≤ p i) ∧
      (∀ k < N, ∑ p, w k p = (geom a).w k) ∧
      ∀ p, ∑ k ∈ range N, w k p ≤ (Fintype.card (Parts I d) : ℝ)⁻¹ := by
  -- Spread the tail mass equally over the compositions still eligible at level k.
  let tail (k : ℕ) (p : Parts I d) :=
    if k ≤ p i then ratio a ^ k / Fintype.card (Parts I (d - k)) else 0
  have nn (k p) : 0 ≤ tail k p := by
    unfold tail
    split
    · exact div_nonneg (pow_nonneg (ratio_nonneg a) _) (Nat.cast_nonneg _)
    · exact le_rfl
  have card_pos (n : ℕ) : 0 < (Fintype.card (Parts I n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have mass (k : ℕ) (hk : k ≤ N) : ∑ p, tail k p = ratio a ^ k := by
    have kd : k ≤ d := by cash
    unfold tail
    rw [← sum_filter, sum_const, ← add_count i kd, nsmul_eq_mul,
      mul_div_cancel₀ _ (card_pos _).ne']
  -- Consecutive differences have the required masses and telescope in each column.
  refine ⟨fun k p => tail k p - tail (k + 1) p, ?_, ?_, ?_, ?_⟩
  · intro k hk p
    apply sub_nonneg.mpr
    by_cases h : k + 1 ≤ p i
    · have kd : k < d := by cash
      have step := ratio_le (I := I) (d := d - (k + 1)) ha (by cash)
      simp only [tail, ite_eq_left h, ite_eq_left (Nat.le_of_succ_le h)]
      rw [show d - k = d - (k + 1) + 1 by omega, pow_succ,
        div_le_div_iff₀ (card_pos _) (card_pos _), mul_assoc]
      exact mul_le_mul_of_nonneg_left step (pow_nonneg (ratio_nonneg a) _)
    · rw [show tail (k + 1) p = 0 from ite_eq_right h]
      exact nn k p
  · intro k p
    contrapose!
    intro h
    simp [tail, h.not_ge, (Nat.lt_succ_of_lt h).not_ge]
  · intro k hk
    rw [sum_sub_distrib, mass k hk.le, mass (k + 1) hk, pow_succ]
    unfold geom
    ring
  · intro p
    rw [sum_range_sub' (fun k => tail k p)]
    simpa [tail] using sub_le_self (tail 0 p) (nn N p)

end Parts

variable [Fintype σ]

open Filter
open scoped Topology

/-- Uniform-register average covers given strict lower bound on
geometric expectation, once all
register totals exceed the requested means times length by enough. -/
theorem survey {A : σ → ℝ} (nn : ∀ s, 0 ≤ A s) (f : (σ → ℕ) → ℝ)
    (mono : Monotone f) (fn : ∀ z, 0 ≤ f z)
    {a b : ℝ} (h : (iid A).Mean f a) (lt : b < a) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : σ → ℕ),
      (∀ s, Fintype.card J * A s + N ≤ D s) →
      b ≤ (∑ m : Reg J D, f (m.copy i)) / Fintype.card (Reg J D) := by
  have hh : Tendsto (fun t : Finset _ => ∑ z ∈ t, (iid A).w z * f z)
      atTop (𝓝 a) := h
  obtain ⟨t, ht⟩ := (hh.eventually (eventually_gt_nhds lt)).exists
  let N := (t.sup fun z => univ.sup z) + 1
  have small (z) (hz : z ∈ t) (s : σ) : z s < N :=
    Nat.lt_succ_of_le ((le_sup (f := z) (mem_univ s)).trans
      (le_sup (f := fun z => univ.sup z) hz))
  refine ⟨N, fun J _ i D hd => ?_⟩
  have : Nonempty J := ⟨i⟩
  choose w pos support mass budget using fun s => Parts.geom_weights i (nn s) (hd s)
  -- Take independent products. A state z contributes only to registers with z ≤ m.copy i.
  let weight (z : σ → ℕ) (m : Reg J D) := ∏ s, w s (z s) (m s)
  have row (z) (hz : z ∈ t) : (iid A).w z = ∑ m, weight z m := by
    unfold weight
    rw [← Fintype.prod_sum (fun s => w s (z s))]
    exact prod_congr rfl fun s _ => (mass s _ (small z hz s)).symm
  have col (m : Reg J D) : ∑ z ∈ t, weight z m ≤ (Fintype.card (Reg J D) : ℝ)⁻¹ := by
    trans ∏ s, ∑ k ∈ range N, w s k (m s)
    · rw [prod_univ_sum]
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun z hz => Fintype.mem_piFinset.mpr fun s => mem_range.mpr (small z hz s)
      · intro z hz _
        exact prod_nonneg fun s _ => pos s _ (mem_range.mp (Fintype.mem_piFinset.mp hz s)) _
    simp only [Reg, Fintype.card_pi, Nat.cast_prod, ← prod_inv_distrib]
    exact prod_le_prod₀
      (fun s _ => sum_nonneg fun k hk => pos s k (mem_range.mp hk) (m s))
      (fun s _ => budget s (m s))
  apply ht.le.trans
  trans ∑ z ∈ t, ∑ m, weight z m * f z
  · apply le_of_eq
    refine sum_congr rfl fun z hz => ?_
    rw [row z hz, sum_mul]
  rw [sum_comm, div_eq_inv_mul, mul_sum]
  refine sum_le_sum fun m _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (col m) (fn _))
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  by_cases zero : weight z m = 0
  · simp [zero]
  have le : z ≤ m.copy i := fun s => support s _ _ (prod_ne_zero_iff.mp zero s (mem_univ s))
  exact mul_le_mul_of_nonneg_left (mono le) (prod_nonneg fun s _ => pos s _ (small z hz s) _)

end OAI.NumberTheory.EllipticRank.Apex
