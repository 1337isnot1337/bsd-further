/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.End.Gaps
public import OAI.NumberTheory.RankCircuits.Window.Lap.End

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma tiny_jitter {C : ℝ}
    (hp : ∀ d, 0 ≤ d → MixedBound S θ d C) :
    ∀ᶠ X in atTop, ∀ P : Palette, ∀ d ≥ 0,
      |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4 := by
  have dec : Tendsto (fun X => C * (X * exp (-X))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
  filter_upwards [eventually_gt_atTop 0,dec.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with X hx h P d hd
  rw [abs_mul, abs_of_nonneg (jitWeight_nonneg _)]
  refine (mul_le_mul (jitWeight_le hx.le) (P.mixedAvg_bound _ _ _ (hp d hd))
    (abs_nonneg _) (exp_pos _).le).trans ?_
  apply le_of_mul_le_mul_right _ hx
  rw [div_mul_eq_mul_div, inv_mul_cancel₀ hx.ne']
  linarith only [h]

lemma SepBound.weaken {U D : ℝ} {F G} (h : SepBound U D F)
    (hle : ∀ d, d ∈ Set.Icc 0 U → G d ≤ F d) :
    SepBound U D G := by
  intro n s x m hx hs hm
  apply le_trans _ (h n s x m hx hs hm)
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hm _).le (hm _).le)
  apply hle
  obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hp
  have ⟨hi,hi'⟩ := hx _ hi
  have ⟨hj,hj'⟩ := hx _ hj
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith,by linarith⟩⟩

private lemma CellBound.wide (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p))
    (hf : KernelFacts S) {C : ℝ} (hp : ∀ d, 0 ≤ d → MixedBound S θ d C)
    {P X U D c} (h : CellBound S θ false P X U D c 1) (hx : 0 < X)
    (hj : ∀ d ≥ 0, |jitWeight X * P.mixedAvg S θ (jitter X) d| ≤ X⁻¹ / 4) :
    SepBound U D (Lap.profile S X (P.zCoeff X) (width^2*c) (P.angular S θ)) := by
  obtain ⟨B,_,hz⟩ := hf.bound_Z
  let H := |P.zCoeff X| * B + jitWeight X * C + C
  have hg (d : ℝ) (hd : 0 ≤ d) : |P.cellAvg X S θ 1 d| ≤ H := by
    rw [Palette.cellAvg, one_mul, Palette.angular, Palette.scalar]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
      (add_le_add ?_ ?_)) (P.mixedAvg_bound _ _ _ (hp d hd)))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hz d hd) (abs_nonneg _)
    · rw [abs_mul,abs_of_nonneg (jitWeight_nonneg _)]
      exact mul_le_mul_of_nonneg_left (P.mixedAvg_bound _ _ _ (hp d hd)) (jitWeight_nonneg _)
  have dec : Tendsto (fun g => exp (-g/2) * H) atTop (𝓝 0) := by
    simpa only [zero_mul,neg_div,Function.comp_apply,id_eq] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id (α := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 2))).mul_const H
  have he : 0 < X⁻¹ / 4 := by positivity
  obtain ⟨g,⟨hu,hg'⟩,hb⟩ := h.gap hS ht ((eventually_ge_atTop U).and
    (dec.eventually (ge_mem_nhds he)))
  have low (d : ℝ) (hd : 0 ≤ d) : -(X⁻¹ / 4) ≤ exp (-g/2)*P.cellAvg X S θ 1 d := by
    refine (abs_le.mp ?_).1
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hg d hd) (exp_pos _).le).trans hg'
  apply (hb.sep ht).weaken
  intro d hd
  obtain ⟨hd₀,hd₁⟩ := hd
  have hl := low (g+d) (by linarith)
  have hr := low (g-d) (by linarith)
  rw [Lap.profile, Palette.echoAvg, one_mul, Palette.cellAvg, Palette.scalar, one_mul]
  linarith only [hl,hr,(abs_le.mp (hj d hd₀)).1]

lemma z_size : ∀ᶠ X in atTop, ∀ P : Palette, |P.zCoeff X| ≤ X^11 := by
  filter_upwards [eventually_ge_atTop (10^12)] with X hx P
  have hx' : 1 ≤ X := by linarith
  calc
    _ ≤ (2*(bank X * 2))^2 := P.zCoeff_le _
    _ = (4*10^5)^2 * X^8 := by unfold bank; ring
    _ ≤ X^3 * X^8 := by
      gcongr
      exact ((by norm_num : (4*(10:ℝ)^5)^2 ≤ 10^12).trans hx).trans
        (le_self_pow₀ hx' (by decide))
    _ = _ := by ring

private def fixed {X : ℝ} (hx : 0 < X) : Palette where
  n := 1
  np := zero_lt_one
  c := fun _ => 2*X^4
  meas := measurable_const
  cap := 4*X^4
  mem := fun _ => ⟨by positivity, by gcongr; norm_num⟩
  base := Measure.dirac 0
  prob := inferInstance

private lemma Palette.angular_close (P : Palette) {ε M d : ℝ}
    (hm : ∀ x, M ≤ P.c x) (hu : ∀ a ≥ M, ∀ b ≥ M, |mixed S θ d a b - K S θ d| ≤ ε) :
    |P.angular S θ d - K S θ d| ≤ ε := by
  have hc (a : Style) : M ≤ P.C a :=
    (hm a.2).trans (le_mul_of_one_le_left (P.mem _).1.le (P.z_lower _))
  let F (a : Two) := mixed S θ d (P.C a.1) (P.C a.2)
  have hi := P.intable_weighted (F := F) (by unfold F; fun_prop) (fun _ => mixed_bound ..)
  have h := P.abs_weighted (F := fun a => F a - K S θ d) (fun a => hu _ (hc a.1) _ (hc a.2))
  simp_rw [mul_sub] at h
  rw [integral_sub hi (P.ff_int.mul_const _), integral_mul_const, P.int_ff, one_mul] at h
  simp only [Palette.angular, Palette.mixedAvg_int, div_one]
  exact h

theorem CellTests.radial {r} (h : CellTests S θ r)
    (hS : Sᶜ.Finite) (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hf : KernelFacts S)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d C) (hu : ∀ ε : ℝ, 0 < ε → ∃ c, ∀ x ≥ 0, ∀ a ≥ c, ∀ b ≥ c,
      |mixed S θ x a b - K S θ x| ≤ ε) : RadialScores S θ r := by
  obtain ⟨C,hC,hp⟩ := hp
  apply radial_of_large S hf ⟨C,hC,fun d hd => (hp d hd).1⟩
  intro c hc
  obtain ⟨c₁,hc₁,h₁⟩ := exists_between hc
  obtain ⟨c',hc',hl⟩ := h c₁ h₁
  obtain ⟨M,hu⟩ := hu _ (mul_pos (pow_pos width_pos 2) (sub_pos.mpr hc₁))
  filter_upwards [hl, eventually_ge_atTop 1, eventually_ge_atTop M, z_size, tiny_jitter hp]
    with X hl hx hm hz hj
  have hx₀ := zero_lt_one.trans_le hx
  let P := fixed hx₀
  have hrank := hl P le_rfl (fun _ => le_rfl) rfl
  refine ⟨P.zCoeff X, hz P, (hrank.wide hS ht hf hp hx₀ (hj P)).weaken ?_⟩
  intro d hd
  have hM (a : ℝ) : M ≤ P.c a := hm.trans ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)))
  have hK := (abs_le.mp (P.angular_close hM (hu d hd.1))).1
  unfold Lap.profile
  linarith only [hK, mul_le_mul_of_nonneg_left hc' (sq_nonneg width)]

end OAI.NumberTheory.RankCircuits.Window
