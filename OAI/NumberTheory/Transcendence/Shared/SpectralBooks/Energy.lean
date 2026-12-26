/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Crossing from quadratic energy bounds

Let `A v` be the least energy cutoff giving log dimension at least `v`.
Only two coarse facts about the count are needed. The cutoff has quadratic
growth, and its jumps in log dimension are negligible. A comparison of
commuting dilations then gives the required energy inequality along a
sequence of arbitrarily large scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
namespace Fermion

open Finset Filter Real
open scoped Topology

/-- Two positive dilation averages commute. If B grows faster on quadratics,
then B f dominates A f at arbitrarily large scales. Otherwise Bⁿ f ≤ Aⁿ f
eventually for each n, contradicting the quadratic bounds on f. -/
theorem dilation (f : ℝ → ℝ) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {L U : ℝ} (hl : 0 < L)
    (hf : ∀ᶠ n in atTop, L * n ^ 2 ≤ f n ∧ f n ≤ U * n ^ 2)
    (gap : 8 * (a ^ 2 + b ^ 2) < c ^ 2 + d ^ 2) :
    ∃ᶠ n in atTop, 8 * (f (a * n) + f (b * n)) ≤ f (c * n) + f (d * n) := by
  by_contra! h
  let A (g : ℝ → ℝ) (x : ℝ) := 8 * (g (a * x) + g (b * x))
  let B (g : ℝ → ℝ) (x : ℝ) := g (c * x) + g (d * x)
  have scale {x : ℝ} (hx : 0 < x) : Tendsto (fun n : ℝ => x * n) atTop atTop :=
    tendsto_id.const_mul_atTop hx
  have step (k : ℕ) : ∀ᶠ n : ℝ in atTop,
      (c ^ 2 + d ^ 2) ^ k * L * n ^ 2 ≤ B^[k] f n ∧
        B^[k] f n ≤ (8 * (a ^ 2 + b ^ 2)) ^ k * U * n ^ 2 ∧
        B (B^[k] f) n ≤ A (B^[k] f) n := by
    induction k with
    | zero =>
      filter_upwards [hf, h] with n hn hm
      simpa [A, B] using And.intro hn.1 (And.intro hn.2 hm.le)
    | succ k ih =>
      filter_upwards [(scale ha).eventually ih, (scale hb).eventually ih,
        (scale hc).eventually ih, (scale hd).eventually ih, ih] with n h₁ h₂ h₃ h₄ h₅
      rw [Function.iterate_succ_apply', pow_succ, pow_succ]
      refine ⟨?_, h₅.2.2.trans ?_, ?_⟩
      · unfold B
        exact le_trans (le_of_eq (by ring)) (add_le_add h₃.1 h₄.1)
      · unfold A
        exact le_trans (mul_le_mul_of_nonneg_left (add_le_add h₁.2.1 h₂.2.1)
          (by norm_num : (0 : ℝ) ≤ 8)) (le_of_eq (by ring))
      · apply le_trans (add_le_add h₃.2.2 h₄.2.2)
        unfold B A
        simp only [← mul_assoc, mul_comm a c, mul_comm a d, mul_comm b c, mul_comm b d]
        exact le_of_eq (by ring)
  have e : 1 < (c ^ 2 + d ^ 2) / (8 * (a ^ 2 + b ^ 2)) := (one_lt_div (by positivity)).mpr gap
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (U / L) e
  obtain ⟨n, ⟨lo, hi, -⟩, hn⟩ := ((step k).and (eventually_gt_atTop 0)).exists
  rw [div_pow, div_lt_div_iff₀ hl (by positivity)] at hk
  nlinarith only [lo, hi, mul_lt_mul_of_pos_right hk (sq_pos_of_pos hn)]

private def count (n : ℕ) := (states n).card

private theorem positive (n : ℕ) : 0 < (count n : ℝ) := by
  exact_mod_cast card_pos.mpr (show (states n).Nonempty from ⟨_, empty_mem_states_nat _⟩)

/-- Every subset of the first n modes is affordable. -/
private theorem lower (n : ℕ) : (n : ℝ) / 2 ≤ log (count (2 * n ^ 2)) := by
  have le : 2 ^ n ≤ count (2 * n ^ 2) := by
    rw [show 2 ^ n = (range n).powerset.card by simp]
    apply card_le_card
    intro s hs
    have sub := mem_powerset.mp hs
    simp only [mem_states, Int.ofNat_le, weight]
    calc
      _ ≤ ∑ _ ∈ s, 2 * n := sum_le_sum fun i hi => by have := mem_range.mp (sub hi); omega
      _ ≤ _ := by
        have h : s.card ≤ n := (card_le_card sub).trans_eq (card_range _)
        simp only [sum_const, smul_eq_mul]
        nlinarith
  have h := log_le_log (x := (2 : ℝ) ^ n) (y := count (2 * n ^ 2)) (by positivity)
    (by exact_mod_cast le)
  rw [log_pow] at h
  have t := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at t
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Bound the finite generating function by the exponential of a geometric sum. -/
private theorem upper (n : ℕ) (u : ℝ) (hu : 0 < u) :
    log (count n) ≤ n / u + u + 1 := by
  let q := exp (-u⁻¹)
  have hq := exp_pos (-u⁻¹)
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by simp [hu])
  have e : (1 - q)⁻¹ ≤ u + 1 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)]
    have t := add_one_le_exp (u⁻¹)
    unfold q
    rw [exp_neg]
    field_simp
    rw [← one_div] at t
    have tt := mul_le_mul_of_nonneg_left t hu.le
    rw [mul_add, mul_one_div_cancel hu.ne'] at tt
    linarith
  have low (s : State) (hs : s ∈ states ↑n) : exp (-(n : ℝ) / u) ≤ ∏ i ∈ s, q ^ i := by
    have hw : weight s ≤ n := Int.ofNat_le.mp (mem_states.mp hs)
    have h : (∑ i ∈ s, (i : ℝ)) ≤ n := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact le_trans (sum_le_sum (fun i _ => by omega : ∀ i ∈ s, i ≤ 2 * i + 1)) hw
    simp_rw [q, ← exp_nat_mul, ← Real.exp_sum, ← sum_mul]
    rw [exp_le_exp, mul_neg, ← div_eq_mul_inv, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right h hu.le)
  have sub : states n ⊆ (range n).powerset := by simp [states]
  rw [add_assoc, ← sub_le_iff_le_add', sub_eq_add_neg, ← neg_div,
    ← log_exp (-(n : ℝ) / u), ← log_mul (positive n).ne' (exp_pos _).ne',
    log_le_iff_le_exp (mul_pos (positive n) (exp_pos _))]
  calc
    _ = ∑ _ ∈ states ↑n, exp (-(n : ℝ) / u) := by simp [count]
    _ ≤ ∑ s ∈ states ↑n, ∏ i ∈ s, q ^ i := sum_le_sum low
    _ ≤ ∏ i ∈ range n, (1 + q ^ i) := by
      rw [prod_one_add]
      exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ ≤ exp (u + 1) := by
      rw [← log_le_iff_le_exp (by positivity), log_prod (fun _ _ => by positivity)]
      refine le_trans (sum_le_sum (g := fun i => q ^ i) (fun i _ => ?_)) ?_
      · linarith [log_le_sub_one_of_pos (show 0 < 1 + q ^ i by positivity)]
      · rw [← tsum_geometric_of_lt_one hq.le hq1] at e
        exact ((summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _
          (fun i _ => by positivity)).trans e

open scoped Classical

private theorem covers (v : ℝ) : ∃ n, v ≤ log (count n) :=
  ⟨_, (show v ≤ ⌈2 * v⌉₊ / (2 : ℝ) by linarith [Nat.le_ceil (2 * v)]).trans (lower _)⟩

private def A (v : ℝ) := Nat.find (covers v)

private theorem bounds : ∀ᶠ v in atTop, 1 / 8 * v ^ 2 ≤ A v ∧ (A v : ℝ) ≤ 18 * v ^ 2 := by
  unfold A
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with v hv
  have p := show 0 < v by linarith
  constructor
  · have e := (Nat.find_spec (covers v)).trans (upper _ (v / 2) (by positivity))
    have h : (v - v / 2 - 1) * (v / 2) ≤ Nat.find (covers v) :=
      (le_div_iff₀ (by positivity : 0 < v / 2)).mp (by linarith)
    nlinarith
  · have e : A v ≤ 2 * ⌈2 * v⌉₊ ^ 2 := Nat.find_min' (covers v)
      ((show v ≤ ⌈2 * v⌉₊ / (2 : ℝ) by linarith [Nat.le_ceil (2 * v)]).trans (lower _))
    apply (Nat.cast_le.mpr e).trans
    push_cast
    nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * v)]

/-- Removing a single occupied mode bounds the ratio of successive counts. -/
private theorem jump {v : ℝ} (hv : 0 < A v) :
    log (count (A v)) ≤ v + log (A v + 1 : ℝ) := by
  let n := A v
  have bound : count n ≤ count (n - 1) * (n + 1) := by
    let l := states ↑(n - 1 : ℕ) ×ˢ range (n + 1)
    let f (z : State × ℕ) := if z.2 = n then z.1 else insert z.2 z.1
    have sub : states ↑n ⊆ l.image f := by
      intro s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact mem_image.mpr ⟨(∅, n), by simp [l, weight], by simp [f]⟩
      have hw := Int.ofNat_le.mp (mem_states.mp hs)
      have h := (mode_lt_weight hi).trans_le hw
      have h' : weight (s.erase i) ≤ n - 1 := by
        have := add_sum_erase s (fun j => 2 * j + 1) hi
        unfold weight at *
        omega
      exact mem_image.mpr ⟨(s.erase i, i), by simp [l, h', h.le], by simp [f, h.ne, hi]⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp [l, count]))
  have lt : log (count (n - 1)) < v := not_le.mp (Nat.find_min (covers v) (Nat.sub_lt hv one_pos))
  have p := positive (n - 1)
  apply (log_le_log (positive n) (Nat.cast_le.mpr bound)).trans
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, log_mul p.ne' (by positivity)]
  gcongr

private theorem tag : Tendsto (fun v => log ((A v : ℝ) + 1) / v) atTop (𝓝 0) := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := (tendsto_const_nhds.div_atTop (a := log 19) (tendsto_id (α := ℝ))).add (hl.const_mul 2)
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with v hv
    exact div_nonneg (log_nonneg (by simp)) hv.le
  filter_upwards [bounds, eventually_ge_atTop 1] with v hv hv1
  dsimp
  rw [← mul_div_assoc, ← add_div, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow (n := 2),
    ← log_mul (by norm_num) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by nlinarith [hv.2])) (by linarith)

open Compound (Input Output)

/-- Two independent labels are used on an input, one unrestricted state on an output. -/
private theorem rates :
    Tendsto (fun v => log (Fintype.card (Input (A v))) / v) atTop (𝓝 2) ∧
    Tendsto (fun v => log (Fintype.card (Output (A v))) / v) atTop (𝓝 1) := by
  have hv : ∀ᶠ v : ℝ in atTop, 0 < v ∧ 0 < A v := by
    filter_upwards [eventually_gt_atTop 0, bounds] with v p h
    exact ⟨p, by exact_mod_cast (show (0 : ℝ) < A v by nlinarith [h.1])⟩
  have h : Tendsto (fun v => log (count (A v)) / v) atTop (𝓝 1) := by
    have h := tag.const_add 1
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · exact hv.mono fun v p => (le_div_iff₀ p.1).mpr (by simpa [A] using Nat.find_spec (covers v))
    filter_upwards [hv] with v p
    exact (div_le_iff₀ p.1).mpr
      (by rw [add_mul, div_mul_cancel₀ _ p.1.ne', one_mul]; exact jump p.2)
  constructor
  · have l := h.sub (tag.const_mul 2)
    rw [mul_zero, sub_zero] at l
    have m : Tendsto (fun v => log (Fintype.card (Label (A v))) / v) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l h ?_ ?_
      · filter_upwards [hv] with v p
        rw [← mul_div_assoc, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow (n := 2),
          ← sub_div, ← log_div (positive _).ne' (by positivity)]
        apply div_le_div_of_nonneg_right _ p.1.le
        exact log_le_log (div_pos (positive _) (by positivity))
          ((div_le_iff₀' (by positivity)).mpr (by exact_mod_cast card_label (A v)))
      filter_upwards [hv] with v p
      have l : 0 < Fintype.card (Label (A v)) := Nat.pos_of_ne_zero fun ht => by
        have hle := card_label (A v)
        rw [ht, mul_zero] at hle
        exact (card_pos.mpr ⟨_, empty_mem_states_nat _⟩).not_ge hle
      apply div_le_div_of_nonneg_right _ p.1.le
      exact log_le_log (by positivity)
        (by rw [Fintype.card_coe, Nat.cast_le]; exact card_filter_le _ _)
    convert m.const_mul 2 using 1
    · funext v
      rw [Fintype.card_prod, ← pow_two, Nat.cast_pow, log_pow, mul_div_assoc]
      norm_num
    · simp
  simpa [Output, count] using h

/-- An arbitrarily small strict slack in squared output rates suffices. -/
theorem scaled {t u r s : ℝ} (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (gap : 2 * (t ^ 2 + u ^ 2) < r ^ 2 + s ^ 2) :
    ∃ H E T W : ℝ → ℕ,
      (∃ᶠ n in atTop, 8 * (H n + E n) ≤ T n + W n) ∧
      Tendsto (fun n ↦ log (Fintype.card (Input (H n))) / n) atTop (𝓝 t) ∧
      Tendsto (fun n ↦ log (Fintype.card (Input (E n))) / n) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ log (Fintype.card (Output (T n))) / n) atTop (𝓝 r) ∧
      Tendsto (fun n ↦ log (Fintype.card (Output (W n))) / n) atTop (𝓝 s) := by
  have scale {f : ℝ → ℝ} {a b : ℝ}
      (h : Tendsto (fun x => f x / x) atTop (𝓝 b)) (ha : 0 < a) :
      Tendsto (fun n => f (a * n) / n) atTop (𝓝 (b * a)) :=
    ((h.comp (tendsto_id.const_mul_atTop ha)).mul_const a).congr fun n => by
      simp only [Function.comp_apply, id_eq, div_mul_eq_div_div_swap]
      field_simp
  have i {a : ℝ} (ha : 0 < a) :
      Tendsto (fun n => log (Fintype.card (Input (A (a / 2 * n)))) / n) atTop (𝓝 a) := by
    simpa only [show (2 : ℝ) * (a / 2) = a by ring] using scale rates.1 (half_pos ha)
  have o {a : ℝ} (ha : 0 < a) :
      Tendsto (fun n => log (Fintype.card (Output (A (a * n)))) / n) atTop (𝓝 a) := by
    simpa only [one_mul] using scale rates.2 ha
  refine ⟨_, _, _, _, ?_, i ht, i hu, o hr, o hs⟩
  exact (dilation (fun x => A x) (half_pos ht) (half_pos hu) hr hs (by norm_num) bounds
    (by linarith)).mono fun n hn => by exact_mod_cast hn

end Fermion
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
