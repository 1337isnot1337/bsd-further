/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.OrbitComparison
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Crossing from quadratic energy bounds

Let `A v` be the least energy cutoff giving log dimension at least `v`.
The cutoff has quadratic growth. At this cutoff the label count is at
most the preceding state count and within a polynomial factor of the current
one. A comparison of commuting dilations gives the energy inequality along
a sequence of arbitrarily large scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
namespace Fermion

open Finset Filter Real
open scoped Topology

/-- Two positive dilation averages commute. If B grows faster on quadratics,
then B f strictly dominates A f at arbitrarily large scales. Otherwise Bⁿ f ≤ Aⁿ f
eventually for each n, contradicting the quadratic bounds on f. -/
theorem dilation_strict (f : ℝ → ℝ) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {L U : ℝ} (hl : 0 < L)
    (hf : ∀ᶠ n in atTop, L * n ^ 2 ≤ f n ∧ f n ≤ U * n ^ 2)
    (gap : 8 * (a ^ 2 + b ^ 2) < c ^ 2 + d ^ 2) :
    ∃ᶠ n in atTop, 8 * (f (a * n) + f (b * n)) < f (c * n) + f (d * n) := by
  by_contra! h
  let A (g : ℝ → ℝ) (x : ℝ) := 8 * (g (a * x) + g (b * x))
  let B (g : ℝ → ℝ) (x : ℝ) := g (c * x) + g (d * x)
  have scale {x : ℝ} (hx : 0 < x) : Tendsto (fun n : ℝ => x * n) atTop atTop :=
    tendsto_id.const_mul_atTop hx
  have monoA {g h : ℝ → ℝ} (le : g ≤ᶠ[atTop] h) : A g ≤ᶠ[atTop] A h := by
    filter_upwards [(scale ha).eventually le, (scale hb).eventually le] with n h₁ h₂
    exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
  have monoB {g h : ℝ → ℝ} (le : g ≤ᶠ[atTop] h) : B g ≤ᶠ[atTop] B h := by
    filter_upwards [(scale hc).eventually le, (scale hd).eventually le] with n h₁ h₂
    exact add_le_add h₁ h₂
  have commute : Function.Commute B A := by
    intro g
    funext n
    simp only [A, B, ← mul_assoc, mul_comm a c, mul_comm a d, mul_comm b c, mul_comm b d]
    ring

  -- Both maps preserve the family of quadratics and multiply its coefficient.
  let Q (v n : ℝ) := v * n ^ 2
  have actA : Function.Semiconj Q (8 * (a ^ 2 + b ^ 2) * ·) A := by
    intro v
    funext n
    dsimp [Q, A]
    ring
  have actB : Function.Semiconj Q ((c ^ 2 + d ^ 2) * ·) B := by
    intro v
    funext n
    dsimp [Q, B]
    ring
  have lo : Q L ≤ᶠ[atTop] f := hf.mono fun _ hn => hn.1
  have hi : f ≤ᶠ[atTop] Q U := hf.mono fun _ hn => hn.2
  have e : 1 < (c ^ 2 + d ^ 2) / (8 * (a ^ 2 + b ^ 2)) := (one_lt_div (by positivity)).mpr gap
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (U / L) e
  have bound : B^[k] (Q L) ≤ᶠ[atTop] A^[k] (Q U) :=
    orbit_compare (EventuallyLE atTop) EventuallyLE.trans (F := B) (G := A) lo hi
      monoB monoA (fun i => Eventually.of_forall fun n =>
        le_of_eq (congrFun (commute (B^[i] f)) n)) h k
  rw [← actB.iterate_right k L, ← actA.iterate_right k U,
    mul_left_iterate, mul_left_iterate] at bound
  obtain ⟨n, hn, hnpos⟩ := (bound.and (eventually_gt_atTop 0)).exists
  rw [div_pow, div_lt_div_iff₀ hl (by positivity)] at hk
  unfold Q at hn
  nlinarith only [hn, mul_lt_mul_of_pos_right hk (sq_pos_of_pos hnpos)]

/-- The non-strict comparison used for the energy cutoffs. -/
theorem dilation (f : ℝ → ℝ) {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {L U : ℝ} (hl : 0 < L)
    (hf : ∀ᶠ n in atTop, L * n ^ 2 ≤ f n ∧ f n ≤ U * n ^ 2)
    (gap : 8 * (a ^ 2 + b ^ 2) < c ^ 2 + d ^ 2) :
    ∃ᶠ n in atTop, 8 * (f (a * n) + f (b * n)) ≤ f (c * n) + f (d * n) := by
  exact (dilation_strict f ha hb hc hd hl hf gap).mono fun _ hn => hn.le

private def count (n : ℕ) := (states n).card

private theorem positive (n : ℕ) : 0 < (count n : ℝ) := by
  exact_mod_cast card_pos.mpr (show (states n).Nonempty from ⟨_, empty_mem_states_nat _⟩)

/-- The first n modes together cost exactly n². -/
private theorem lower (n : ℕ) : (n : ℝ) / 2 ≤ log (count (n ^ 2)) := by
  have full : weight (range n) = n ^ 2 := by
    unfold weight
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have le : 2 ^ n ≤ count (n ^ 2) := by
    rw [show 2 ^ n = (range n).powerset.card by simp]
    refine card_le_card (fun s hs => mem_states.mpr (Int.ofNat_le.mpr ?_))
    exact (sum_le_sum_of_subset (mem_powerset.mp hs)).trans_eq full
  have h := log_le_log (x := (2 : ℝ) ^ n) (y := count (n ^ 2)) (by positivity)
    (by exact_mod_cast le)
  rw [log_pow] at h
  nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n]

/-- Use the actual odd costs. Each mode's weight is at most the drop of
the exponential tail between the two adjacent even costs. -/
private theorem upper (n : ℕ) (u : ℝ) (hu : 0 < u) :
    log (count n) ≤ n / u + u / 2 := by
  let q (i : ℕ) := exp (-(↑(2 * i + 1) : ℝ) / u)
  let tail (i : ℕ) := exp (-(2 * (i : ℝ)) / u) * (u / 2)
  have step (i) : q i ≤ tail i - tail (i + 1) := by
    have h := (div_le_iff₀ hu).mp (self_le_sinh_iff.mpr (show 0 ≤ 1 / u by positivity))
    calc
      _ ≤ q i * sinh (1 / u) * u := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (exp_pos _).le h
      _ = _ := by
        rw [sinh_eq, ← mul_div_assoc, mul_sub]
        dsimp [q, tail]
        rw [← exp_add, ← exp_add]
        push_cast
        ring_nf
  have low (s : State) (hs : s ∈ states ↑n) : exp (-(n : ℝ) / u) ≤ ∏ i ∈ s, q i := by
    have hw : weight s ≤ n := Int.ofNat_le.mp (mem_states.mp hs)
    simp only [q, ← Real.exp_sum, div_eq_mul_inv, ← sum_mul, sum_neg_distrib, ← Nat.cast_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hw))
      (inv_nonneg.mpr hu.le))
  rw [← sub_le_iff_le_add', sub_eq_add_neg, ← neg_div,
    ← log_exp (-(n : ℝ) / u), ← log_mul (positive n).ne' (exp_pos _).ne',
    log_le_iff_le_exp (mul_pos (positive n) (exp_pos _))]
  calc
    _ = ∑ _ ∈ states ↑n, exp (-(n : ℝ) / u) := by simp [count]
    _ ≤ ∑ s ∈ states ↑n, ∏ i ∈ s, q i := sum_le_sum low
    _ ≤ ∏ i ∈ range n, (1 + q i) := by
      rw [prod_one_add]
      exact sum_le_sum_of_subset_of_nonneg (by simp [states]) fun _ _ _ => by unfold q; positivity
    _ ≤ exp (∑ i ∈ range n, q i) := prod_one_add_le_exp_sum _ (fun _ => (exp_pos _).le)
    _ ≤ exp (u / 2) := by
      rw [exp_le_exp]
      refine (sum_le_sum (fun i _ => step i)).trans ?_
      rw [sum_range_sub']
      simpa [tail] using sub_le_self (tail 0) (show 0 ≤ tail n by unfold tail; positivity)

open scoped Classical

private theorem covers (v : ℝ) : ∃ n, v ≤ log (count n) :=
  ⟨_, (show v ≤ ⌈2 * v⌉₊ / (2 : ℝ) by linarith [Nat.le_ceil (2 * v)]).trans (lower _)⟩

private def A (v : ℝ) := Nat.find (covers v)

private theorem bounds : ∀ᶠ v in atTop, 1 / 2 * v ^ 2 ≤ A v ∧ (A v : ℝ) ≤ 9 * v ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
  have p : 0 < v := by linarith
  constructor
  · have e := (Nat.find_spec (covers v)).trans (upper _ v p)
    have h := (le_div_iff₀ p).mp (sub_le_iff_le_add.mpr e)
    unfold A
    nlinarith
  · have e : A v ≤ ⌈2 * v⌉₊ ^ 2 := Nat.find_min' (covers v)
      ((show v ≤ ⌈2 * v⌉₊ / (2 : ℝ) by linarith [Nat.le_ceil (2 * v)]).trans (lower _))
    apply (Nat.cast_le.mpr e).trans
    push_cast
    nlinarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * v)]

/-- A label has known total energy. Removing any occupied mode therefore
loses no information: the energy deficit determines the missing mode. -/
private theorem card_label_le (n : ℕ) : Fintype.card (Label n) ≤ count (n - 1) := by
  let restore (s : State) :=
    if weight s = (level n).2 then s else insert (((level n).2 - weight s - 1) / 2) s
  rw [Fintype.card_coe]
  unfold count
  apply card_le_card_of_surjOn restore
  intro s hs
  have e := label_weight (H := n) ⟨s, hs⟩
  change weight s = (level n).2 at e
  have le := Int.ofNat_le.mp (mem_states.mp (mem_filter.mp hs).1)
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨∅, empty_mem_states_nat _, ite_eq_left e⟩
  have hw : 2 * i + 1 + weight (s.erase i) = weight s :=
    add_sum_erase s (fun j => 2 * j + 1) hi
  refine ⟨s.erase i, mem_states.mpr (by omega), ?_⟩
  unfold restore
  rw [ite_eq_right (by omega), show ((level n).2 - weight (s.erase i) - 1) / 2 = i by omega,
    insert_erase hi]

open Compound (Input Output)

/-- Two independent labels are used on an input, one unrestricted state on an output. -/
private theorem rates :
    Tendsto (fun v => log (Fintype.card (Input (A v))) / v) atTop (𝓝 2) ∧
    Tendsto (fun v => log (Fintype.card (Output (A v))) / v) atTop (𝓝 1) := by
  -- At the first cutoff the target lies between the two rates.
  -- The number of possible shells is bounded by a fixed power of v.
  let L (v : ℝ) := (Fintype.card (Label (A v)) : ℝ)
  have bracket : ∀ᶠ v : ℝ in atTop, log (L v) / v ≤ 1 ∧ 1 ≤ log (count (A v)) / v ∧
      log (count (A v)) / v ≤ log (v ^ 6) / v + log (L v) / v := by
    filter_upwards [eventually_ge_atTop 10, bounds] with v hv h
    have p : 0 < v := by linarith
    have hn : 0 < A v := by exact_mod_cast (show (0 : ℝ) < A v by nlinarith [h.1])
    have shells : ((A v : ℝ) + 1) ^ 2 ≤ v ^ 6 := by
      rw [show 6 = 3 * 2 from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity)
        (by nlinarith [h.2, mul_le_mul_of_nonneg_right hv (sq_nonneg v)]) _
    have hm : (count (A v) : ℝ) ≤ v ^ 6 * L v := by
      unfold L
      refine le_trans ?_ (mul_le_mul_of_nonneg_right shells (Nat.cast_nonneg _))
      exact_mod_cast card_label (A v)
    have hl := pos_of_mul_pos_right ((positive _).trans_le hm) (by positivity)
    have lt : log (count (A v - 1)) < v :=
      not_le.mp (Nat.find_min (covers v) (Nat.sub_lt hn one_pos))
    refine ⟨(div_le_one p).mpr ((log_le_log hl (Nat.cast_le.mpr (card_label_le _))).trans lt.le),
      (one_le_div p).mpr (Nat.find_spec (covers v)), ?_⟩
    rw [← add_div, ← log_mul (by positivity) hl.ne']
    exact div_le_div_of_nonneg_right (log_le_log (positive _) hm) p.le
  have err : Tendsto (fun v : ℝ => log (v ^ 6) / v) atTop (𝓝 0) := by
    simpa [log_pow, mul_div_assoc] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 6
  have m : Tendsto (fun v => log (L v) / v) atTop (𝓝 1) := by
    have low := err.const_sub 1
    rw [sub_zero] at low
    exact low.squeeze' tendsto_const_nhds
      (bracket.mono fun _ h => sub_le_iff_le_add'.mpr (h.2.1.trans h.2.2))
      (bracket.mono fun _ h => h.1)
  constructor
  · simpa [Input, Fintype.card_prod, ← pow_two, log_pow, mul_div_assoc, L] using m.const_mul 2
  have high := err.add m
  rw [zero_add] at high
  simp only [Output, Fintype.card_coe]
  exact tendsto_const_nhds.squeeze' high
    (bracket.mono fun _ h => h.2.1) (bracket.mono fun _ h => h.2.2)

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
