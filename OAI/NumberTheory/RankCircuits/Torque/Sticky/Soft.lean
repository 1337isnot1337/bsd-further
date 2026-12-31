/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Rank
public import OAI.NumberTheory.RankCircuits.Window.Heat.Clip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Window Filter
open scoped Topology

def soft (t v : ℝ) := v - clip t v

lemma soft_neg (t v : ℝ) : soft t (-v) = -soft t v := by unfold soft; rw [clip_neg]; ring

lemma soft_eq {t v} (ht : |v| ≤ t) : soft t v = 0 := sub_eq_zero.mpr (clip_of_abs_le ht).symm

/-- On nonnegative velocities the residual is the positive part of the excess. -/
lemma soft_of_nonneg {t v} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    soft t v = max (v - t) 0 := by
  rw [soft, clip_eq_min_max ht, max_eq_right ((neg_nonpos.mpr ht).trans hv)]
  rw [sub_inf, sub_self]

lemma soft_sub_left (t t' v : ℝ) : |soft t v - soft t' v| ≤ |t-t'| := by
  rw [soft, soft, sub_sub_sub_cancel_left, abs_sub_comm]
  exact clip_sub_left_le ..

lemma soft_sub (t v w : ℝ) : |soft t v - soft t w| ≤ 2*|v-w| := by
  rw [soft, soft, sub_sub_sub_comm, two_mul]
  exact (abs_sub ..).trans <| add_le_add le_rfl (clip_sub_le ..)

/-- Direction at the clipped velocity; pulse sign breaks ties. -/
def aim (s t v : ℝ) : ℝ :=
  if t < v then
    1
  else if t < -v then
    -1
  else
    s

lemma aim_sign {s} (hs : IsSign s) (t v) : IsSign (aim s t v) := by
  unfold aim
  split
  · left; rfl
  split
  · right; rfl
  · exact hs

lemma aim_eq (s) {t v} (hv : |v| ≤ t) : aim s t v = s := by
  rw [aim, ite_eq_right (not_lt.mpr (abs_le.mp hv).2)]
  exact ite_eq_right (not_lt.mpr (neg_le.mpr (abs_le.mp hv).1))

/-- Outside a nonnegative threshold, both pulses use the sign of the velocity.
The same sign gives the residual at every nonnegative level. -/
lemma aim_outside {t v} (ht : 0 ≤ t) (hv : t < |v|) :
    ∃ d, IsSign d ∧ (∀ s, aim s t v = d) ∧
      ∀ u, 0 ≤ u → soft u v = d * max (|v| - u) 0 := by
  rcases lt_abs.mp hv with h | h
  · have hp := ht.trans h.le
    refine ⟨1, Or.inl rfl, fun _ => ite_eq_left h, fun u hu => ?_⟩
    rw [abs_of_nonneg hp, soft_of_nonneg hu hp, one_mul]
  · have hn := neg_nonneg.mp (ht.trans h.le)
    refine ⟨-1, Or.inr rfl, ?_, fun u hu => ?_⟩
    · intro s
      rw [aim, ite_eq_right (hn.trans ht).not_gt, ite_eq_left h]
    · rw [abs_of_nonpos hn, ← soft_of_nonneg hu (neg_nonneg.mpr hn), soft_neg, neg_one_mul, neg_neg]

lemma aim_mul_soft {t v} (ht : 0 ≤ t) (hv : t < |v|) (s) {u} (hu : 0 ≤ u) :
    aim s t v * soft u v = max (|v| - u) 0 := by
  obtain ⟨d, hd, direction, residual⟩ := aim_outside ht hv
  rw [direction, residual u hu, ← mul_assoc, ← pow_two, hd.square, one_mul]

lemma abs_soft {t} (ht : 0 ≤ t) (v) : |soft t v| = max (|v|-t) 0 := by
  rcases le_or_gt |v| t with h | h
  · rw [soft_eq h, abs_zero, max_eq_right (sub_nonpos.mpr h)]
  obtain ⟨d, hd, _, residual⟩ := aim_outside ht h
  rw [residual t ht, abs_mul, hd.abs, one_mul, abs_of_nonneg (le_max_right _ _)]

lemma abs_soft_mono {t t' v v'} (ht : 0 ≤ t) (ht' : t ≤ t') (hv : |v'| ≤ |v|) :
    |soft t' v'| ≤ |soft t v| := by
  rw [abs_soft ht, abs_soft (ht.trans ht')]
  exact max_le_max (sub_le_sub hv ht') le_rfl

lemma aim_soft {t} (ht : 0 ≤ t) {t'} (ht' : t ≤ t') (s v) :
    aim s t v * soft t' v = |soft t' v| := by
  rcases le_or_gt |v| t with h | h
  · rw [soft_eq (h.trans ht'), mul_zero, abs_zero]
  rw [aim_mul_soft ht h s (ht.trans ht'), abs_soft (ht.trans ht')]

/-- For each real a and nonnegative threshold t, all sufficiently small
positive steps h give the affine update and the signed margin a * h.
The same steps work for both signs and every lower threshold 0 ≤ u ≤ t. -/
lemma aim_step {t} (ht : 0 ≤ t) (v a : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      soft (t + h) v = soft t v - h * (aim 1 t v + aim (-1) t v) / 2 ∧
      ∀ {s}, IsSign s → ∀ {u}, 0 ≤ u → u ≤ t →
        a * h ≤ aim s t v * (soft u v + s * (t - u + a * h)) := by
  rcases le_or_gt |v| t with hv | hv
  · filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    constructor
    · have inside := hv.trans (le_add_of_nonneg_right hp.le)
      rw [aim_eq 1 hv, aim_eq (-1) hv, soft_eq hv, soft_eq inside]
      ring
    -- The extra pulse t - u covers the residual at the lower threshold.
    intro s hs u hu hut
    have bound : |s * soft u v| ≤ t - u := by
      rw [abs_mul, hs.abs, one_mul, abs_soft hu]
      exact max_le (sub_le_sub hv le_rfl) (sub_nonneg.mpr hut)
    rw [aim_eq s hv, mul_add, ← mul_assoc, ← pow_two, hs.square, one_mul]
    linarith only [(abs_le.mp bound).1]
  -- Keep the step and twice the pulse magnitude within the excess.
  have cont : ContinuousWithinAt (fun h => t + h + 2 * |a * h|) (Set.Ioi 0) 0 := by
    fun_prop
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), t + h + 2 * |a * h| < |v| :=
    cont.tendsto.eventually_lt_const (by simpa using hv)
  filter_upwards [self_mem_nhdsWithin, small] with h (hp : 0 < h) bound
  constructor
  · obtain ⟨d, _, direction, residual⟩ := aim_outside ht hv
    have below : t + h ≤ |v| := by linarith only [bound, abs_nonneg (a * h)]
    rw [direction, direction, residual (t + h) (add_nonneg ht hp.le), residual t ht,
      max_eq_left (sub_nonneg.mpr below), max_eq_left (sub_nonneg.mpr hv.le)]
    ring
  intro s hs u hu hut
  -- Either sign costs at most t - u plus the pulse magnitude.
  have pulse : |aim s t v * (s * (t - u + a * h))| ≤ t - u + |a * h| := by
    rw [abs_mul, (aim_sign hs ..).abs, one_mul, abs_mul, hs.abs, one_mul]
    exact (abs_add_le ..).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hut)])
  rw [mul_add, aim_mul_soft ht hv s hu, max_eq_left (sub_nonneg.mpr (hut.trans hv.le))]
  linarith only [bound, hp, (abs_le.mp pulse).1, le_abs_self (a * h)]

/-- A pulse of size t - u compensates for using threshold u instead of t.
For 0 ≤ u ≤ t and fixed a, the signed margin is at least a * h for all
sufficiently small positive h. -/
lemma aim_margin {u t} (hu : 0 ≤ u) (hut : u ≤ t) (v) {s} (hs : IsSign s) (a : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), a * h ≤ aim s t v * (soft u v + s * (t - u + a * h)) :=
  (aim_step (hu.trans hut) v a).mono fun _ step => step.2 hs hu hut

lemma aim_slope {t} (ht : 0 ≤ t) (v) {s} (hs : IsSign s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ aim s t v * (soft t v + s*h) := by
  simpa only [sub_self, zero_add, one_mul] using aim_margin ht le_rfl v hs 1

lemma aim_tick {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), soft (t+h) v =
      soft t v - h*(aim 1 t v + aim (-1) t v)/2 :=
  (aim_step ht v 1).mono fun _ step => step.1

end OAI.NumberTheory.RankCircuits.Sticky
