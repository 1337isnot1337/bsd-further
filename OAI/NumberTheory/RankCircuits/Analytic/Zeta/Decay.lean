/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel

/-! Dyadic decay bounds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Set Filter

variable {K : Type*} [Field K] [NumberField K]
variable (w : Spectrum K)

namespace Spectrum

def h := 1 + ‖w.z‖
def mass := 1 / (‖w.z‖ * ‖1-w.z‖)

lemma h_one : 1 ≤ w.h := by unfold h; simp
lemma h_pos : 0 < w.h := lt_of_lt_of_le zero_lt_one w.h_one

variable [IsGalois ℚ K]

lemma one_sub_ne : 1 - w.z ≠ 0 :=
  sub_ne_zero.mpr (fun e ↦ (by simpa [← e] using w.strip.2))

lemma mass_pos : 0 < w.mass :=
  one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))

end Spectrum

variable (K) [IsGalois ℚ K]

lemma mass_bound : ∃ B : ℝ, 0 < B ∧ ∀ w : Spectrum K, w.mass * w.h ^ 2 ≤ B := by
  obtain ⟨B,hB⟩ := ((spectrum_finite K 1).image (fun w ↦ w.mass * w.h ^ 2)).bddAbove
  refine ⟨max B 8, by cash, fun w ↦ ?_⟩
  by_cases hw : ‖w.z‖ ≤ 2^1
  · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
  apply le_sup_of_le_right
  rw [Spectrum.mass, one_div, inv_mul_le_iff₀ (by have := w.ne; have := w.one_sub_ne; positivity)]
  have ht := norm_sub_norm_le w.z 1
  rw [norm_sub_rev, norm_one] at ht
  cash unfold [Spectrum.h]

private lemma gap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a ≤ 2 * (1 - (2 : ℝ) ^ (-a)) := by
  -- Bernoulli's inequality at 1/2 gives (1/2)^a ≤ 1 - a/2.
  have h := rpow_one_add_le_one_add_mul_self (by norm_num : (-1 : ℝ) ≤ -1 / 2) ha.le ha'
  rw [rpow_neg_eq_inv_rpow, show (2 : ℝ)⁻¹ = 1 + -1 / 2 by norm_num]
  linarith

lemma weighted_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ S : Finset (Spectrum K), ∑ w ∈ S, w.mass * w.h ^ (1-a) ≤ D / a^2 := by
  obtain ⟨B,hB,hb⟩ := mass_bound K
  obtain ⟨C,hC,hc⟩ := packet_card K
  let F := 4 * C * B
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F * 4, by positivity, fun a ha ha' S ↦ ?_⟩
  let r := (2:ℝ)^(-a)
  have hr : 0 < r := by unfold r; positivity
  have hg : a ≤ 2 * (1 - r) := gap ha ha'
  -- Group the zeros by height and sum only over the shells that meet S.
  choose shell lo hi using fun w : Spectrum K ↦
    exists_nat_pow_near w.h_one (by norm_num : (1 : ℝ) < 2)
  have grouped : ∑ w ∈ S, w.mass * w.h ^ (1 - a) ≤
      F * ∑ j ∈ S.image shell, (j + 1 : ℝ) * r ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem shell),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    let T := S.filter fun w ↦ shell w = n
    -- The upper edge bounds the count. The lower edge bounds each weight.
    have hT : T ⊆ packet K (n + 1) := by
      intro w hw
      rw [mem_packet, ← (Finset.mem_filter.mp hw).2]
      exact (le_add_of_nonneg_left zero_le_one).trans (hi w).le
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n + 1))
    have count : (T.card : ℝ) ≤ 4 * C * (n + 1) * 2 ^ n := by
      cash only [hcard, hC] unfold [bill]
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ n)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _w ∈ T, B * r ^ n := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have low : 2 ^ n ≤ w.h := (Finset.mem_filter.mp hw).2 ▸ lo w
        have decay : w.h ^ (-a) ≤ r ^ n := by
          unfold r
          rw [rpow_pow_comm (by norm_num)]
          exact rpow_le_rpow_of_nonpos (by positivity) low (neg_nonpos.mpr ha.le)
        rw [sub_eq_add_neg, rpow_add w.h_pos, rpow_one]
        cash only [hb w, low, decay, w.mass_pos, hr, rpow_pos_of_pos w.h_pos (-a)]
      _ = (T.card : ℝ) * (B * r ^ n) := by simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
        unfold F
        ring
  have hs : HasSum (fun j : ℕ ↦ (j+1 : ℝ) * r^j) (1/(1-r)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (by cash : ‖r‖ < 1)
  refine grouped.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  refine (hs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
  rw [hs.tsum_eq, div_le_div_iff₀ (by cash [1-r]) (by positivity)]
  cash

lemma summable_weighted_mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Summable (fun w : Spectrum K ↦ w.mass * w.h ^ (1-a)) :=
  let ⟨_,_,h⟩ := weighted_mass K
  summable_of_sum_le (fun w ↦ mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')

lemma summable_mass : Summable (Spectrum.mass (K := K)) := by
  simpa using summable_weighted_mass K zero_lt_one le_rfl

lemma summable_sqrt : Summable (fun w : Spectrum K ↦ w.mass * √w.h) := by
  simp only [Real.sqrt_eq_rpow]
  rw [show (1:ℝ)/2 = 1-1/2 from by norm_num]
  exact summable_weighted_mass K (by norm_num) (by norm_num)

end OAI.NumberTheory.RankCircuits.Zeta
