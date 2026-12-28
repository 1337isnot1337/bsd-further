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

/-- Compare two antitone families against the drop of a fixed antitone profile.
On each short interval the error is bounded by the mesh times the drop,
plus the endpoint tolerance times the length. Both quantities telescope. -/
theorem integral_sub_lt {ι : Type*} {L : Filter ι} {u v : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Ici a))
    (hu : ∀ᶠ i in L, AntitoneOn (u i) (Ici a))
    (hv : ∀ᶠ i in L, AntitoneOn (v i) (Ici a))
    (point : ∀ x y, a ≤ x → x ≤ y → ∀ z, f x - f y < z → ∀ᶠ i in L, u i x - v i y ≤ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, (∫ t in a..b, u i t) - (∫ t in a..b, v i t) < ε := by
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hε (f a - f b + (b - a))
  -- Keep the base point fixed so each new increment adds to the previous bound.
  let P (x : ℝ) := ∀ᶠ i in L, (∫ t in a..x, u i t) - (∫ t in a..x, v i t) ≤
    (f a - f x + (x - a)) * d
  suffices P b from this.mono fun _ h => h.trans_lt small
  refine Subdivision.advance (P := P) hd hab (by simp [P]) ?_
  intro x y hx hxy _ width prev
  filter_upwards [hu, hv, prev, point x y hx hxy.le _ (lt_add_of_pos_right _ hd)]
    with i h k left gap
  have hy := hx.trans hxy.le
  have top := (primitive_bounds h self_mem_Ici hx hy hxy.le).2
  have bot := (primitive_bounds k self_mem_Ici hx hy hxy.le).1
  have drop := sub_nonneg.mpr (hf hx hy hxy.le)
  linarith only [left, top, bot, mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right width drop]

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
  -- Apply the same endpoint comparison in both directions.
  have fixed : ∀ᶠ _ in l, AntitoneOn g (Ici a) := Eventually.of_forall fun _ => gm
  have upper := integral_sub_lt (u := f) (v := fun _ => g) hab gm hm fixed
    (fun x y hx _ z hz => (((ht x hx).sub_const (g y)).eventually_lt_const hz).mono
      fun _ hi => hi.le) hp
  have lower := integral_sub_lt (u := fun _ => g) (v := f) hab gm fixed hm
    (fun x y hx hxy z hz => (((ht y (hx.trans hxy)).const_sub (g x)).eventually_lt_const hz).mono
      fun _ hi => hi.le) hp
  filter_upwards [upper, lower] with i up lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [lo], up⟩

theorem quadrature {a b δ r : ℝ} {f g F : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b)) (hg : AntitoneOn g (Icc a b))
    (h : ∀ {t u}, a ≤ t → t ≤ u → u ≤ b →
      F t - F u ≤ (u - t) * (f t - g u) + δ)
    (hd : 0 ≤ δ) (hr : 0 < r) {t u : ℝ} (ht : a ≤ t) (le : t ≤ u) (hu : u ≤ b) :
    F t - F u ≤ (∫ v in t..u, f v - g v) +
      r * ((f t - f u) + (g t - g u)) + (1 + (u - t) / r) * δ := by
  -- After subtracting the endpoint correction, each short step costs at most δ.
  let D (x : ℝ) := F x + ((∫ v in t..x, f v) - (∫ v in t..x, g v)) - r * (f x + g x)
  have tm : t ∈ Icc a b := ⟨ht, le.trans hu⟩
  have short {x y} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) (hs : y - x ≤ r) :
      D x ≤ D y + δ := by
    have xm : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
    have ym : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
    have drop := add_nonneg (sub_nonneg.mpr (hf xm ym hxy)) (sub_nonneg.mpr (hg xm ym hxy))
    unfold D
    linarith only [h hx hxy hy, (primitive_bounds hf tm xm ym hxy).1,
      (primitive_bounds hg tm xm ym hxy).2, mul_le_mul_of_nonneg_right hs drop]
  -- Allow one initial short step and one more δ for each full step of length r.
  have bound : D t ≤ D u + (1 + (u - t) / r) * δ := by
    refine march (P := fun x => x ≤ u → D t ≤ D x + (1 + (x - t) / r) * δ) hr le ?_ ?_ le_rfl
    · intro x hx near hxu
      have hδ := mul_nonneg (div_nonneg (sub_nonneg.mpr hx) hr.le) hd
      linarith only [short ht hx (hxu.trans hu) (by linarith), hδ]
    · intro x hx ih hxu
      have hxy : x ≤ x + r := le_add_of_nonneg_right hr.le
      have step := short (ht.trans hx) hxy (hxu.trans hu) (by linarith)
      rw [show x + r - t = x - t + r by ring, add_div, div_self hr.ne']
      linarith only [ih (hxy.trans hxu), step]
  have sub : uIcc t u ⊆ Icc a b := ordConnected_Icc.uIcc_subset tm ⟨ht.trans le, hu⟩
  rw [intervalIntegral.integral_sub (hf.mono sub).intervalIntegrable (hg.mono sub).intervalIntegrable]
  simp only [D, intervalIntegral.integral_same] at bound
  linarith only [bound]

/-- If each increment of ℓ dominates the right endpoint rectangle, the total
increment dominates the integral. For every mesh bound r > 0, quadrature
bounds the integral minus the total increment by r times the drop of f. -/
theorem integral_le_increment (hf : Antitone f) (ℓ : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ ℓ y - ℓ x) :
    (∫ u in a..b, f u) ≤ ℓ b - ℓ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt hε (f a - f b)
  -- The right endpoint enters quadrature with a minus sign, so integrate 0 - f.
  have step {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      ℓ x - ℓ y ≤ (y - x) * (0 - f y) + 0 := by
    simpa only [zero_sub, mul_neg, add_zero, neg_sub] using neg_le_neg (h x y hx hxy hy)
  have bound := quadrature (f := fun _ => 0) (F := ℓ) antitoneOn_const
    (hf.antitoneOn (Icc a b)) step (le_refl 0) hr le_rfl hab le_rfl
  simp at bound
  linarith only [bound, small]


end OAI.NumberTheory.BSD.RADCOM.Darboux
