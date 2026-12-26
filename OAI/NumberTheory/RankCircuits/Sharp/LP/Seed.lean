/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Exchange
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Finset
namespace Integral

variable {z K X : ℝ} {H L : ℝ → Set Pair}

/-- Sum the exchange inequalities over a dyadic grid. At step i, high
column j uses low column j + 4 ^ i, so all needed partners lie in the
same padded grid. The unused low increments are nonnegative. -/
lemma width (a : AtWidth H L X K)
    (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2 : ℝ) ≤ n) (hz : z = 1 / n) :
    ∃ u ∈ Set.Icc 0 1, ∃ h ∈ H u,
      h.x ≤ X + 100 * z * (X + K) ∧ h.d ≤ (X + 100 * z * (X + K)) / z ^ 2 := by
  have zp : 0 < z := by rw [hz]; positivity
  have small : z ≤ 1 / 2 := by rw [hz]; gcongr
  have z1 : z < 1 := by linarith
  have hz₁ := sub_nonneg.mpr z1.le
  obtain ⟨D, hH⟩ := a.high
  -- Start where the uniform bound D costs at most z.
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (z * (D + 1)) (by norm_num : (1 : ℝ) < 4)
  let δ := z / 2 ^ N
  let t (i : ℕ) := δ * 2 ^ i
  have last : t N = z := div_mul_cancel₀ _ (by positivity)
  have pos (i) : 0 < t i := by unfold t δ; positivity
  have sq (i) : t i ^ 2 = δ ^ 2 * 4 ^ i := by
    unfold t
    rw [mul_pow, pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have start : t 0 ^ 2 * (D + 1) ≤ z := by
    have hδ : δ ^ 2 = z ^ 2 / 4 ^ N := by unfold δ; rw [div_pow, pow_right_comm]; norm_num
    rw [sq, pow_zero, mul_one, hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linear_combination z * hN.le
  let q := n * 4 ^ N
  let m := q + 4 ^ N
  let u (j : ℕ) := z * δ ^ 2 * j
  have np : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have hq : 0 < q := Nat.mul_pos np (by positivity)
  have ratio : z * q = (4 : ℝ) ^ N := by
    simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hz]
    field_simp
  have count : (m : ℝ) = (1 + z) * q := by
    unfold m
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, one_mul, ratio]
  have mem {j} (hj : j < m) : u j ∈ Set.Icc 0 1 := by
    refine ⟨by unfold u; positivity, ?_⟩
    calc
      u j ≤ z * δ ^ 2 * m := by unfold u; gcongr
      _ = (1 + z) * (δ ^ 2 * (z * q)) := by rw [count]; ring
      _ = (1 + z) * z ^ 2 := by rw [ratio, ← sq, last]
      _ ≤ (1 + 1 / 2) * (1 / 2) ^ 2 := by gcongr
      _ ≤ 1 := by norm_num
  have hi {j} (hj : j < q) := mem (hj.trans_le (Nat.le_add_right q (4 ^ N)))
  have lo {j} (hj : j < m) : u j ∈ Set.Icc 0 2 :=
    ⟨(mem hj).1, (mem hj).2.trans (by norm_num)⟩
  let high (j i) := margin K z (H (u j)) (t i)
  let low (j i) := B (L (u j)) ((1 - z) * t i ^ 2)
  have inc (i : ℕ) (h : i ∈ range N) :
      ∑ j ∈ range q, (high j (i + 1) - high j i) ≤ ∑ j ∈ range m, (low j (i + 1) - low j i) := by
    have h' := (mem_range.mp h).le
    have sh {j} (hj : j < q) : j + 4 ^ i < m :=
      Nat.add_lt_add_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) h')
    have dbl : t (i + 1) = 2 * t i := by unfold t; ring
    have le : t i ≤ z := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h') (by positivity : 0 ≤ δ)).trans_eq last
    apply sum_le_sum_of_injOn (· + 4 ^ i) (fun _ _ _ _ => add_right_cancel)
    · exact image_subset_iff.mpr fun _ hj => mem_range.mpr (sh (mem_range.mp hj))
    · intro j hj
      have hu := hi (mem_range.mp hj)
      have hv := lo (sh (mem_range.mp hj))
      have gap : u (j + 4 ^ i) - u j = z * t i ^ 2 := by rw [sq]; unfold u; push_cast; ring
      have lt : u j < u (j + 4 ^ i) := sub_pos.mp (gap.symm ▸ mul_pos zp (sq_pos_of_pos (pos i)))
      have ex := a.exchange _ hu _ ⟨lt, hv.2⟩
      rw [gap] at ex
      unfold high low
      rw [dbl]
      exact exchange (hH _ hu) (a.low _ hv) (pos i) le z1 hk ex
    · intro j hj _
      unfold low
      rw [dbl]
      exact sub_nonneg.mpr (Budget.mono (a.low _ (lo (mem_range.mp hj))) (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (t i)]) hz₁))
  -- Telescope each column, then use one high column no dearer than the average.
  have total := sum_le_sum inc
  rw [sum_comm, sum_comm (s := range N)] at total
  simp_rw [sum_range_sub] at total
  obtain ⟨j, hj, gain⟩ : ∃ j ∈ range q, high j N - high j 0 ≤ (1 + z) * (X + 2 * z * K) := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr hq.ne')
    refine total.trans ((sum_le_card_nsmul _ _ (X + 2 * z * K) ?_).trans ?_)
    · intro j hj
      have h : Budget (L (u j)) X K := a.low _ (lo (mem_range.mp hj))
      unfold low
      rw [last]
      refine (sub_le_self _ (h.nonneg (by positivity))).trans ((h.upper (by positivity)).trans ?_)
      have he : 0 ≤ z - (1 - z) * z ^ 2 := by nlinarith [pow_nonneg zp.le 3]
      nlinarith [mul_nonneg he (show 0 ≤ K + 1 by linarith)]
    · rw [sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul, count]
      exact le_of_eq (by ring)
  have hu := hi (mem_range.mp hj)
  have ok : Budget (H (u j)) 0 D := hH _ hu
  have init : B (H (u j)) (t 0 ^ 2) ≤ z := (ok.upper (sq_nonneg _)).trans (by simpa using start)
  have cheap : B (H (u j)) (z ^ 2) < X + 100 * z * (X + K) := by
    unfold high margin at gain
    rw [last] at gain
    apply lt_of_mul_lt_mul_left _ hz₁
    have slack : 0 < 48 * z * X + 30 * z * K := by positivity
    linear_combination gain + (1 - z) * init + 32 * (1 - z) * K * (pos 0).le +
      slack + (100 * z * X + 70 * z * K) * small + z * hk + sq_nonneg z
  obtain ⟨_, ⟨h, hh, rfl⟩, cost⟩ := exists_lt_of_csInf_lt (ok.ne.image _) cheap
  obtain ⟨hx', hd⟩ := ok.1 h hh
  unfold value at cost
  refine ⟨_, hu, h, hh, ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · linear_combination cost.le + z ^ 2 * hd
  · linarith only [hx', cost, sq_nonneg z]

end Integral

open Filter
variable {K X p : ℝ} {R : Region}

lemma Seed.integrate (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (n : ℕ) (hn : (2:ℝ) ≤ n) :
    let z : ℝ := 1/n
    Reach R (X + 100*z*(X+K)) ((X + 100*z*(X+K)) / z^2) := by
  apply Eventually.frequently
  filter_upwards [seed] with w hw
  obtain ⟨_,a⟩ := hw
  exact Integral.width a hk hx n hn rfl

lemma Seed.precise (seed : Seed R X K) (hk : 1 ≤ K) (hx : 0 ≤ X)
    (hp : 0 < p) : ∃ d, Reach R (X+p) d := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2 (100*(X+K)/p))
  obtain ⟨hn,bd⟩ := max_le_iff.mp hn.le
  refine ⟨_, (seed.integrate hk hx n hn).mono (add_le_add le_rfl ?_) le_rfl⟩
  rw [show 100*(1/(n:ℝ))*(X+K) = 100*(X+K)/n by ring]
  exact (div_le_iff₀' (by positivity)).mpr ((div_le_iff₀ hp).mp bd)
