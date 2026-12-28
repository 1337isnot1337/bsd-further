/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Join.FlagCone
import OAI.NumberTheory.BSD.RADCOM.Darboux
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Observable limits on uniformly bounded flags
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology MeasureTheory Set

variable {ι : Type*} {l : Filter ι}

section Integral
open intervalIntegral

attribute [local instance] cutTheoryCone

private lemma layer {N : Type*} [RankLat N] [FTh N] {x : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) :
    len x = (∫ t in a..b, len (cut x t)) + total N * a := by
  rw [← rate_F, ← len_anchor, ← sub_eq_iff_eq_add, integral_of_le hab]
  rw [← gap_of_ge hx.1, ← integral_gap_cut,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b)]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp
    rw [cut_anchor, ite_eq_right ht.1.not_ge, gap_of_ge bot_le, len_bot, sub_zero]
  · intro t ht
    apply gap_of_le
    rcases le_or_gt t a with h|h
    · rw [cut_anchor, ite_eq_left h]; exact le_top
    · rw [hx.cut_bot (lt_of_not_ge (fun g => ht ⟨h,g⟩))]
      exact bot_le

private lemma area_formula {N : Type*} [RankLat N] [FTh N] {x y : F N} {a b : ℝ}
    (hab : a ≤ b) (hx : InCap a b x) (hy : InCap a b y) :
    dist x y ^ 2 = 2 * ∫ t in 0..(b - a), call x y t + call y x t := by
  let := FTh.theory N
  rw [integral_of_le (sub_nonneg.mpr hab), ← area_bt, area]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro t ht
  have h : b - a < t := lt_of_not_ge fun g => ht.2 ⟨ht.1,g⟩
  rw [call, call, gap_of_le (hy.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hx.shift _).1)),
    gap_of_le (hx.2.trans ((anchor_mono (by linarith : b ≤ a+t)).trans (hy.shift _).1)), add_zero]

end Integral

attribute [local instance] cutTheoryCone

variable [l.NeBot] {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, FTh (L i)]
variable {M : Type*} [RankLat M] [FTh M] (c : RankCone l L M r)
variable {x y : ∀ i, F (L i)}

lemma tendsto_len_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * len (x i)) l (𝓝 (len (c.limF x))) := by
  obtain ⟨a,b,hab,he,-⟩ := hx.common hx
  let g (t : ℝ) := len (c.lim (fun i => cut (x i) t))
  have e : (∫ t in a..b, len (cut (c.limF x) t)) = ∫ t in a..b, g t := by
    have h : ∀ᵐ t ∂volume, ContinuousAt (cut (c.limF x)) t :=
      ae_iff.mpr ((countable_cut _).measure_zero _)
    exact intervalIntegral.integral_congr_ae (h.mono fun _ ht _ => congrArg _ (c.cut_limF_eq hx ht))
  rw [layer hab (c.inCap_limF he), e]
  have ht : Tendsto (fun i => ∫ t in a..b, r i * len (cut (x i) t)) l (𝓝 (∫ t in a..b, g t)) :=
    Darboux.tendsto_integral (f := fun i t => r i * len (cut (x i) t)) (g := g) hab
      (c.nonneg.mono fun _ hi _ _ _ _ h => mul_le_mul_of_nonneg_left (len_mono (antitone_cut _ h)) hi)
      (fun _ _ => c.tendsto_len _)
  apply (ht.add (c.tendsto_total.mul_const a)).congr'
  filter_upwards [he] with i hi
  rw [intervalIntegral.integral_const_mul, layer hab hi, mul_add, mul_assoc]

lemma tendsto_gap_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 (gap (c.limF x) (c.limF y))) := by
  simp_rw [gap_eq, mul_sub]
  rw [← c.limF_inf hx hy]
  exact (c.tendsto_len_limF hx).sub (c.tendsto_len_limF (hx.inf hy))

lemma tendsto_call_limF (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => r i * call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simp_rw [call]
  rw [← c.limF_shift hx]
  exact c.tendsto_gap_limF hy (hx.shift _)

lemma tendsto_dist_sq_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * dist (x i) (y i)^2) l (𝓝 (dist (c.limF x) (c.limF y)^2)) := by
  obtain ⟨a,b,hab,h,g⟩ := hx.common hy
  have ht := Darboux.tendsto_integral
    (f := fun i t => r i * (call (x i) (y i) t + call (y i) (x i) t))
    (g := fun t => call (c.limF x) (c.limF y) t + call (c.limF y) (c.limF x) t)
    (sub_nonneg.mpr hab)
    (c.nonneg.mono fun _ hi =>
      (((antitone_call ..).add (antitone_call ..)).const_mul hi).antitoneOn _)
    (fun t _ => ((c.tendsto_call_limF hx hy t).add (c.tendsto_call_limF hy hx t)).congr fun _ =>
      (mul_add ..).symm)
  rw [area_formula hab (c.inCap_limF h) (c.inCap_limF g)]
  apply (ht.const_mul 2).congr'
  filter_upwards [h,g] with i hi gi
  rw [intervalIntegral.integral_const_mul, area_formula hab hi gi, mul_left_comm]

lemma tendsto_size_sq_limF (hx : Uniform l x) :
    Tendsto (fun i => r i * size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_sq_limF hx uniform_zero

lemma tendsto_dist_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => Real.sqrt (r i) * dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq dist_nonneg]
    using (c.tendsto_dist_sq_limF hx hy).sqrt

lemma tendsto_size_limF (hx : Uniform l x) :
    Tendsto (fun i => Real.sqrt (r i) * size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [size, c.limF_zero] using c.tendsto_dist_limF hx uniform_zero

lemma tendsto_pair_limF (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => r i * pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simp_rw [pair]
  refine ((((c.tendsto_size_sq_limF hx).add (c.tendsto_size_sq_limF hy)).sub
    (c.tendsto_dist_sq_limF hx hy)).div_const 2).congr fun i => ?_
  ring

open scoped unitInterval

omit [l.NeBot] in
lemma Uniform.chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    Uniform l (fun i => chord (x i) (y i) t) := by
  simp_rw [chord_eq_cadd]
  exact (hx.dil _).cadd (hy.dil _)

lemma limF_chord (hx : Uniform l x) (hy : Uniform l y) (t : I) :
    c.limF (fun i => chord (x i) (y i) t) = chord (c.limF x) (c.limF y) t := by
  apply eq_chord
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hx)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_left, mul_left_comm]
  · exact le_of_tendsto_of_tendsto' (c.tendsto_dist_limF (hx.chord hy _) hy)
      ((c.tendsto_dist_limF hx hy).const_mul _) fun _ => by rw [dist_chord_right, mul_left_comm]

lemma limF_cadd (hx : Uniform l x) (hy : Uniform l y) :
    c.limF (fun i => cadd (x i) (y i)) = cadd (c.limF x) (c.limF y) := by
  simp_rw [cadd_eq]
  rw [c.limF_dil (hx.chord hy _), c.limF_chord hx hy]

lemma limF_le_iff (hx : Uniform l x) (hy : Uniform l y) :
    c.limF x ≤ c.limF y ↔ Tendsto (fun i => r i * gap (x i) (y i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ c.tendsto_gap_limF hx hy, tendsto_nhds_unique (c.tendsto_gap_limF hx hy)⟩

section Unit
variable (c : RankCone l L M)

lemma tendsto_len_limF' (hx : Uniform l x) :
    Tendsto (fun i => len (x i)) l (𝓝 (len (c.limF x))) := by
  simpa only [one_mul] using c.tendsto_len_limF hx

lemma tendsto_call_limF' (hx : Uniform l x) (hy : Uniform l y) (t : ℝ) :
    Tendsto (fun i => call (x i) (y i) t) l (𝓝 (call (c.limF x) (c.limF y) t)) := by
  simpa only [one_mul] using c.tendsto_call_limF hx hy t

lemma tendsto_size_sq_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)^2) l (𝓝 (size (c.limF x)^2)) := by
  simpa only [one_mul] using c.tendsto_size_sq_limF hx

lemma tendsto_dist_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => dist (x i) (y i)) l
      (𝓝 (dist (c.limF x) (c.limF y))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_dist_limF hx hy

lemma tendsto_size_limF' (hx : Uniform l x) :
    Tendsto (fun i => size (x i)) l (𝓝 (size (c.limF x))) := by
  simpa only [Real.sqrt_one, one_mul] using c.tendsto_size_limF hx

lemma tendsto_pair_limF' (hx : Uniform l x) (hy : Uniform l y) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair (c.limF x) (c.limF y))) := by
  simpa only [one_mul] using c.tendsto_pair_limF hx hy

end Unit

section Lifting

variable {a b : ℝ}

private def step {N : Type*} [RankLat N] [FTh N] (a b : ℝ) (u : N) : F N :=
  shift (dil (b - a) (indic u)) a

private lemma cut_step {N : Type*} [RankLat N] [FTh N] (u : N) (t : ℝ) :
    cut (step a b u) t = if t ≤ a then ⊤ else if t ≤ b then u else ⊥ := by
  rw [step, cut_shift, cut_dil_ind]
  simp only [sub_nonpos, sub_le_sub_iff_right]

/-- Lift a bounded flag along a cone surjective on cuts. The finite infimum
and supremum at each rational include all relevant earlier indices. Thus
every ordered pair of levels has a common witness at the earlier index. -/
lemma exists_limF (surj : Function.Surjective c.lim) (hab : a ≤ b)
    {z : F M} (hz : InCap a b z) :
    ∃ x, (∀ i, InCap a b (x i)) ∧ c.limF x = z := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  let r n := (f n : ℝ)
  have dense {s t : ℝ} (h : s < t) : ∃ n, s < r n ∧ r n < t := by
    obtain ⟨q, hq⟩ := exists_rat_btwn h
    obtain ⟨n, rfl⟩ := hf q
    exact ⟨n, hq⟩
  choose u hu using fun n => surj (cut z (r n))
  let lo n := ((Finset.range (n + 1)).filter fun j => r j ≤ r n).inf u
  let hi n := ((Finset.range (n + 1)).filter fun j => r n ≤ r j).sup u
  have cross {m n} (h : r m ≤ r n) : lo n ≤ hi m := by
    obtain ⟨j, hj, hk, hm, hn⟩ : ∃ j, j ≤ n ∧ j ≤ m ∧ r m ≤ r j ∧ r j ≤ r n := by
      rcases le_total m n with e|e
      · exact ⟨m, e, le_rfl, le_rfl, h⟩
      · exact ⟨n, le_rfl, e, h, le_rfl⟩
    exact le_trans (Finset.inf_le (f := u) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hn⟩))
      (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hm⟩))
  have lower n : cut z (r n) ≤ c.hom (lo n) := by
    unfold lo
    rw [map_finset_inf]
    exact Finset.le_inf fun j hj => (antitone_cut z (Finset.mem_filter.mp hj).2).trans (hu j).ge
  have upper m : c.hom (hi m) ≤ cut z (r m) := by
    unfold hi
    rw [map_finset_sup]
    exact Finset.sup_le fun j hj => (hu j).le.trans (antitone_cut z (Finset.mem_filter.mp hj).2)

  let := fun i => WBT.cond (F (L i))
  let x n i := step a (min b (r n)) (lo n i)
  let w i := ⨆ n, x n i
  have cap n i : InCap a b (x n i) := by
    refine ⟨anchor_le_iff.mpr (by simp [x, cut_step]), le_anchor_iff.mpr ?_⟩
    intro t ht
    unfold x
    rw [cut_step, ite_eq_right (hab.trans_lt ht).not_ge,
      ite_eq_right ((min_le_left ..).trans_lt ht).not_ge]
  have le n i : x n i ≤ w i := le_ciSup (f := fun n => x n i)
    ⟨anchor b, forall_mem_range.mpr fun n => (cap n i).2⟩ n
  have hw i : InCap a b (w i) :=
    ⟨(cap 0 i).1.trans (le ..), ciSup_le fun n => (cap n i).2⟩
  refine ⟨w, hw, c.limF_eq ⟨a, b, .of_forall hw⟩ ?_ ?_⟩
  · intro t
    rcases le_or_gt t a with h|ha
    · exact le_top.trans (hz.cut_top h).ge
    apply ge_of_tendsto ((cut_left z t).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨m, h, ht⟩ := dense (show s < t from hs)
    refine le_trans (c.monotone ?_) ((upper m).trans (antitone_cut z h.le))
    intro i
    have bound : w i ≤ step (max a (r m)) b (hi m i) := by
      apply ciSup_le
      intro n
      apply le_iff_cut.mpr
      intro v
      unfold x
      rw [cut_step, cut_step]
      rcases le_or_gt v (max a (r m)) with hv|hv
      · rw [ite_eq_left hv]
        exact le_top
      rw [ite_eq_right hv.not_ge, ite_eq_right (max_lt_iff.mp hv).1.not_ge]
      split
      · rename_i hv'
        rw [ite_eq_left (le_min_iff.mp hv').1]
        exact cross ((max_lt_iff.mp hv).2.le.trans (le_min_iff.mp hv').2) i
      · exact bot_le
    refine (cut_mono bound t).trans ?_
    rw [cut_step, ite_eq_right (max_lt ha ht).not_ge]
    split <;> first | exact le_rfl | exact bot_le
  · intro s t h
    rcases le_or_gt s a with hs|hs
    · exact le_top.trans (c.lim_top.ge.trans (c.monotone fun i => ((hw i).cut_top hs).ge))
    rcases lt_or_ge b t with ht|ht
    · exact (hz.cut_bot ht).le.trans bot_le
    obtain ⟨n, hs', ht'⟩ := dense h
    refine (antitone_cut z ht'.le).trans ((lower n).trans (c.monotone fun i => ?_))
    refine le_trans ?_ (cut_mono (le n i) s)
    unfold x
    rw [cut_step, ite_eq_right hs.not_ge, ite_eq_left (le_min (h.le.trans ht) hs'.le)]

end Lifting
end OAI.NumberTheory.BSD.RADCOM.RankCone
