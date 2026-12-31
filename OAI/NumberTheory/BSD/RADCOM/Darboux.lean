/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.Subdivision
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing integrals of antitone profiles

A finite subdivision works for an arbitrary filter. Only the comparison at
the two endpoints of each subinterval needs to hold eventually.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Darboux
open Filter MeasureTheory Set Topology

variable {a b d : ℝ}

export Subdivision (march)

/-- Chain a comparison on short intervals by joining adjacent pieces. -/
lemma march_trans (hd : 0 < d) {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (short : ∀ x y, a ≤ x → x ≤ y → y - x ≤ d → P x y)
    (join : ∀ x y, a ≤ x → x ≤ y → P a x → P x y → P a y) :
    P a b :=
  march hd hab (fun x hx h => short a x le_rfl hx (by linarith)) fun x hx hp =>
    have hxy : x ≤ x + d := le_add_of_nonneg_right hd.le
    join x (x + d) hx hxy hp (short _ _ hx hxy (by linarith))

variable {f : ℝ → ℝ}

private lemma integral_bounds (hf : AntitoneOn f (Icc a b)) (hab : a ≤ b) :
    (∫ u in a..b, f u) ∈ Icc ((b - a) * f b) ((b - a) * f a) := by
  have int : IntervalIntegrable f volume a b :=
    (show AntitoneOn f (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  constructor
  · simpa using intervalIntegral.integral_mono_on hab intervalIntegrable_const int
      fun u hu => hf hu (right_mem_Icc.mpr hab) hu.2
  · simpa using intervalIntegral.integral_mono_on hab int intervalIntegrable_const
      fun u hu => hf (left_mem_Icc.mpr hab) hu hu.1

lemma upper (hf : Antitone f) (hab : a ≤ b) :
    (∫ u in a..b, f u) ≤ (b - a) * f a :=
  (integral_bounds (hf.antitoneOn _) hab).2

lemma lower (hf : Antitone f) (hab : a ≤ b) :
    (b - a) * f b ≤ ∫ u in a..b, f u :=
  (integral_bounds (hf.antitoneOn _) hab).1

lemma telescope (hf : Antitone f) (a b c : ℝ) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable

/-- For an antitone function on an interval, the change in its integral
from a fixed base point lies between the two endpoint rectangles. -/
private lemma primitive_bounds {s : Set ℝ} [hs : OrdConnected s] {c : ℝ}
    (hf : AntitoneOn f s) (hc : c ∈ s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    (∫ u in c..b, f u) - (∫ u in c..a, f u) ∈ Icc ((b - a) * f b) ((b - a) * f a) := by
  have int {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : IntervalIntegrable f volume x y :=
    (hf.mono (hs.uIcc_subset hx hy)).intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left (int hc hb) (int hc ha)]
  exact integral_bounds (hf.mono (hs.out ha hb)) hab

/-- Pointwise limits commute with integration on a finite interval for eventually
antitone profiles. A single finite subdivision works for the whole filter. -/
theorem tendsto_integral {ι : Type*} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ι} [l.NeBot]
    (hab : a ≤ b) (hm : ∀ᶠ i in l, AntitoneOn (f i) (Ici a))
    (ht : ∀ x, a ≤ x → Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => ∫ x in a..b, f i x) l (𝓝 (∫ x in a..b, g x)) := by
  have gm : AntitoneOn g (Ici a) :=
    fun _ hx _ hy h => le_of_tendsto_of_tendsto (ht _ hy) (ht _ hx)
      (hm.mono (fun _ hm => hm hx hy h))
  refine Metric.tendsto_nhds.mpr fun ε hp => ?_
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hp (g a - g b + (b - a))
  -- Track the absolute error. On each subinterval the endpoint errors
  -- cost at most d times the length, and the drops of g telescope.
  let P (x : ℝ) := ∀ᶠ i in l, |(∫ t in a..x, f i t) - (∫ t in a..x, g t)| ≤
    (g a - g x + (x - a)) * d
  simp only [Real.dist_eq]
  suffices P b from this.mono fun _ h => h.trans_lt small
  refine Subdivision.advance (P := P) hd hab (by simp [P]) ?_
  intro x y hx hxy _ width prev
  have hy := hx.trans hxy.le
  filter_upwards [hm, prev, Metric.tendsto_nhds.mp (ht x hx) d hd,
    Metric.tendsto_nhds.mp (ht y hy) d hd] with i hi h ex ey
  rw [Real.dist_eq, abs_lt] at ex ey
  have u := primitive_bounds hi self_mem_Ici hx hy hxy.le
  have v := primitive_bounds gm self_mem_Ici hx hy hxy.le
  have drop := mul_le_mul_of_nonneg_right width (sub_nonneg.mpr (gm hx hy hxy.le))
  rw [abs_le] at h ⊢
  constructor
  · linarith only [h.1, u.1, v.2, drop, mul_le_mul_of_nonneg_left ey.1.le (sub_nonneg.mpr hxy.le)]
  · linarith only [h.2, u.2, v.1, drop, mul_le_mul_of_nonneg_left ex.2.le (sub_nonneg.mpr hxy.le)]

/-- Suppose the loss of D on each subinterval of [a, b] is at most its length
times the drop of an antitone function s, plus δ ≥ 0. For r > 0, the drops
telescope with coefficient r and at most 1 + (b - a) / r steps contribute δ. -/
private lemma quadrature_bound {δ r : ℝ} (D : ℝ → ℝ) {s : ℝ → ℝ}
    (hs : AntitoneOn s (Icc a b)) (hd : 0 ≤ δ) (hr : 0 < r) (hab : a ≤ b)
    (loss : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      D x - D y ≤ (y - x) * (s x - s y) + δ) :
    D a - D b ≤ r * (s a - s b) + (1 + (b - a) / r) * δ := by
  refine march (P := fun x => x ≤ b →
    D a - D x ≤ r * (s a - s x) + (1 + (x - a) / r) * δ) hr hab ?_ ?_ le_rfl
  · intro x hx near hxb
    -- Only the initial interval needs the comparison with r.
    have ha := left_mem_Icc.mpr hab
    have xm : x ∈ Icc a b := ⟨hx, hxb⟩
    have drop := sub_nonneg.mpr (hs ha xm hx)
    have width : x - a ≤ r := by linarith
    have hδ := mul_nonneg (div_nonneg (sub_nonneg.mpr hx) hr.le) hd
    linarith only [loss a x ha xm hx, mul_le_mul_of_nonneg_right width drop, hδ]
  · intro x hx ih hy
    have hxy : x ≤ x + r := le_add_of_nonneg_right hr.le
    have step := loss x (x + r) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
    rw [show x + r - a = x - a + r by ring, add_div, div_self hr.ne']
    linarith only [ih (hxy.trans hy), step]

theorem quadrature {a b δ r : ℝ} {f g F : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b)) (hg : AntitoneOn g (Icc a b))
    (h : ∀ {t u}, a ≤ t → t ≤ u → u ≤ b →
      F t - F u ≤ (u - t) * (f t - g u) + δ)
    (hd : 0 ≤ δ) (hr : 0 < r) {t u : ℝ} (ht : a ≤ t) (le : t ≤ u) (hu : u ≤ b) :
    F t - F u ≤ (∫ v in t..u, f v - g v) +
      r * ((f t - f u) + (g t - g u)) + (1 + (u - t) / r) * δ := by
  -- The gap between the two endpoint rectangles is the length times the drop of f + g.
  have sub := Icc_subset_Icc ht hu
  have tm : t ∈ Icc a b := sub (left_mem_Icc.mpr le)
  let D (x : ℝ) := F x + ((∫ v in t..x, f v) - (∫ v in t..x, g v))
  have bound := quadrature_bound D ((hf.add hg).mono sub) hd hr le (by
    intro x y hx hy hxy
    unfold D
    linarith only [h (sub hx).1 hxy (sub hy).2, (primitive_bounds hf tm (sub hx) (sub hy) hxy).1,
      (primitive_bounds hg tm (sub hx) (sub hy) hxy).2])
  rw [← uIcc_of_le le] at sub
  rw [intervalIntegral.integral_sub (hf.mono sub).intervalIntegrable (hg.mono sub).intervalIntegrable]
  simp only [D, intervalIntegral.integral_same] at bound
  linarith only [bound]

/-- On every subinterval, bounding the loss of F by the two outer endpoint
rectangles is equivalent to bounding it by the integral of the difference.
Only the two profiles need to be antitone. -/
theorem endpoint_iff {a b : ℝ} {F f g : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b)) (hg : AntitoneOn g (Icc a b)) :
    (∀ x y, a ≤ x → x ≤ y → y ≤ b → F x - F y ≤ (y - x) * (f x - g y)) ↔
    (∀ x y, a ≤ x → x ≤ y → y ≤ b → F x - F y ≤ ∫ t in x..y, f t - g t) := by
  constructor
  · intro h x y hx hxy hy
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr, small⟩ := exists_pos_mul_lt hε ((f x - f y) + (g x - g y))
    have bound := quadrature (F := F) hf hg
      (fun ht htu hu => (h _ _ ht htu hu).trans_eq (add_zero _).symm)
      (le_refl 0) hr hx hxy hy
    rw [mul_zero, add_zero] at bound
    linarith only [bound, small]
  · intro h x y hx hxy hy
    have xm : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
    have ym : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
    have sub := uIcc_subset_Icc xm ym
    have upper := (primitive_bounds hf xm xm ym hxy).2
    have lower := (primitive_bounds hg xm xm ym hxy).1
    rw [intervalIntegral.integral_same, sub_zero] at upper lower
    refine (h x y hx hxy hy).trans ?_
    rw [intervalIntegral.integral_sub (hf.mono sub).intervalIntegrable
      (hg.mono sub).intervalIntegrable, mul_sub]
    exact sub_le_sub upper lower

/-- Left endpoint rectangles bounding increments from above give an integral upper bound. -/
theorem increment_le_integral (hf : Antitone f) (ℓ : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → ℓ y - ℓ x ≤ (y - x) * f x) :
    ℓ b - ℓ a ≤ ∫ u in a..b, f u := by
  have cmp := endpoint_iff (a := a) (b := b) (F := fun x => -ℓ x)
    (hf.antitoneOn _) (g := fun _ => 0) (fun _ _ _ _ _ => le_rfl)
  simp only [neg_sub_neg, sub_zero] at cmp
  exact cmp.mp h a b le_rfl hab le_rfl

/-- Right endpoint rectangles bounding increments from below give an integral lower bound. -/
theorem integral_le_increment (hf : Antitone f) (ℓ : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ ℓ y - ℓ x) :
    (∫ u in a..b, f u) ≤ ℓ b - ℓ a := by
  have cmp := endpoint_iff (a := a) (b := b) (F := ℓ)
    (f := fun _ => 0) (fun _ _ _ _ _ => le_rfl) (hf.antitoneOn _)
  simp only [zero_sub, mul_neg, intervalIntegral.integral_neg] at cmp
  have bound := cmp.mp (by
    intro x y hx hxy hy
    rw [← neg_sub (ℓ y) (ℓ x), neg_le_neg_iff]
    exact h x y hx hxy hy) a b le_rfl hab le_rfl
  rwa [← neg_sub (ℓ b) (ℓ a), neg_le_neg_iff] at bound

end OAI.NumberTheory.BSD.RADCOM.Darboux
