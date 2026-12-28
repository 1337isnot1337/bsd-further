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
  unfold soft
  rw [← abs_neg, show -(v-clip t v - (v-clip t' v)) = clip t v - clip t' v by ring]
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

/-- Outside the threshold, the direction recovers the positive part of the
excess at every nonnegative threshold u, independently of the pulse. -/
lemma aim_mul_soft {t v} (ht : 0 ≤ t) (hv : t < |v|) (s) {u} (hu : 0 ≤ u) :
    aim s t v * soft u v = max (|v| - u) 0 := by
  rcases lt_abs.mp hv with h | h
  · have hp := ht.trans h.le
    rw [aim, ite_eq_left h, one_mul, abs_of_nonneg hp, soft_of_nonneg hu hp]
  · have hn := neg_nonneg.mp (ht.trans h.le)
    rw [aim, ite_eq_right (hn.trans ht).not_gt, ite_eq_left h, neg_one_mul, abs_of_nonpos hn,
      ← soft_neg, soft_of_nonneg hu (neg_nonneg.mpr hn)]

lemma aim_v {t} (ht : 0 ≤ t) {v} (hv : t < |v|) (s) : aim s t v * v = |v| := by
  simpa only [soft, clip_comm 0, clip_zero, sub_zero, max_eq_left (abs_nonneg v)]
    using aim_mul_soft ht hv s le_rfl

lemma abs_soft {t} (ht : 0 ≤ t) (v) : |soft t v| = max (|v|-t) 0 := by
  rcases le_or_gt |v| t with h | h
  · rw [soft_eq h, abs_zero, max_eq_right (sub_nonpos.mpr h)]
  have e := congrArg abs (aim_mul_soft ht h 1 ht)
  have nn : 0 ≤ max (|v| - t) 0 := le_max_right _ _
  rwa [abs_mul, (aim_sign (Or.inl rfl) t v).abs, one_mul, abs_of_nonneg nn] at e

lemma abs_soft_mono {t t' v v'} (ht : 0 ≤ t) (ht' : t ≤ t') (hv : |v'| ≤ |v|) :
    |soft t' v'| ≤ |soft t v| := by
  rw [abs_soft ht, abs_soft (ht.trans ht')]
  exact max_le_max (sub_le_sub hv ht') le_rfl

lemma aim_soft {t} (ht : 0 ≤ t) {t'} (ht' : t ≤ t') (s v) :
    aim s t v * soft t' v = |soft t' v| := by
  rcases le_or_gt |v| t with h | h
  · rw [soft_eq (h.trans ht'), mul_zero, abs_zero]
  rw [aim_mul_soft ht h s (ht.trans ht'), abs_soft (ht.trans ht')]

lemma eventually_walk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : f 0 < g 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≤ g t :=
  (Tendsto.eventually_lt (hf.continuousWithinAt) (hg.continuousWithinAt) h).mono fun _ => le_of_lt

/-- A pulse of size t - u compensates for using threshold u instead of t.
For 0 ≤ u ≤ t and fixed a, the signed margin is at least a * h for all
sufficiently small positive h. -/
lemma aim_margin {u t} (hu : 0 ≤ u) (hut : u ≤ t) (v) {s} (hs : IsSign s) (a : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), a * h ≤ aim s t v * (soft u v + s * (t - u + a * h)) := by
  rcases le_or_gt |v| t with hv | hv
  · have bound : |s * soft u v| ≤ t - u := by
      rw [abs_mul, hs.abs, one_mul, abs_soft hu]
      exact max_le (sub_le_sub hv le_rfl) (sub_nonneg.mpr hut)
    filter_upwards with h
    rw [aim_eq s hv, mul_add, ← mul_assoc, ← pow_two, hs.square, one_mul]
    linarith [(abs_le.mp bound).1]
  -- Outside the threshold the margin is already strict at h = 0.
  apply eventually_walk
  · fun_prop
  · fun_prop
  have lower : -1 ≤ aim s t v * s := by
    apply (abs_le.mp _).1
    rw [abs_mul, (aim_sign hs ..).abs, hs.abs, one_mul]
  rw [mul_zero, add_zero, mul_add, aim_mul_soft (hu.trans hut) hv s hu, ← mul_assoc,
    max_eq_left (sub_nonneg.mpr (hut.trans hv.le))]
  linarith only [hv, mul_le_mul_of_nonneg_right lower (sub_nonneg.mpr hut)]

lemma aim_slope {t} (ht : 0 ≤ t) (v) {s} (hs : IsSign s) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ aim s t v * (soft t v + s*h) := by
  simpa only [sub_self, zero_add, one_mul] using aim_margin ht le_rfl v hs 1

lemma aim_tick {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), soft (t+h) v =
      soft t v - h*(aim 1 t v + aim (-1) t v)/2 := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards [self_mem_nhdsWithin] with h (hp : 0 < h)
    rw [aim_eq 1 u, aim_eq (-1) u, soft_eq u, soft_eq (u.trans (by linarith))]
    ring
  -- Until the threshold reaches |v|, both pulses remove h in the same direction.
  have same : aim (-1) t v = aim 1 t v := by
    apply mul_right_cancel₀ (abs_pos.mp (ht.trans_lt u))
    rw [aim_v ht u, aim_v ht u]
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr u)] with h ⟨hp, tick⟩
  have below : t + h ≤ |v| := by linarith
  have sign : IsSign (aim 1 t v) := aim_sign (Or.inl rfl) t v
  have ne : aim 1 t v ≠ 0 := abs_pos.mp (zero_lt_one.trans_eq sign.abs.symm)
  apply mul_left_cancel₀ ne
  rw [same, mul_sub, aim_mul_soft ht u 1 (add_nonneg ht hp.le), aim_mul_soft ht u 1 ht,
    max_eq_left (sub_nonneg.mpr below), max_eq_left (sub_nonneg.mpr u.le)]
  linear_combination h * sign.square

end OAI.NumberTheory.RankCircuits.Sticky
