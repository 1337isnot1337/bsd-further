/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing integrals of antitone profiles

A finite subdivision works for an arbitrary filter. Only the comparison at
the two endpoints of each subinterval needs to hold eventually.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Darboux
open Filter MeasureTheory Set

variable {a b d : ℝ}

/-- Start somewhere in the first strip, then take steps of length `d`. -/
lemma march (hd : 0 < d) {P : ℝ → Prop} (hab : a ≤ b)
    (start : ∀ x, a ≤ x → x < a + d → P x)
    (step : ∀ x, a ≤ x → P x → P (x + d)) :
    P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / d)
  rw [div_lt_iff₀ hd] at hn
  induction n generalizing b with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_neg] at hn
    exact (not_lt_of_ge hab hn).elim
  | succ n ih =>
    push_cast at hn
    by_cases h : a ≤ b - d
    · simpa using step (b - d) h (ih h (by linarith))
    · exact start b hab (by linarith)

/-- Chain a comparison on short intervals by joining adjacent pieces. -/
lemma march_trans (hd : 0 < d) {P : ℝ → ℝ → Prop} (hab : a ≤ b)
    (short : ∀ x y, a ≤ x → x ≤ y → y - x ≤ d → P x y)
    (join : ∀ x y, a ≤ x → x ≤ y → P a x → P x y → P a y) :
    P a b :=
  march hd hab (fun x hx h => short a x le_rfl hx (by linarith)) fun x hx hp =>
    have hxy : x ≤ x + d := le_add_of_nonneg_right hd.le
    join x (x + d) hx hxy hp (short _ _ hx hxy (by linarith))

variable {f : ℝ → ℝ}

lemma upper (hf : Antitone f) (hab : a ≤ b) :
    (∫ u in a..b, f u) ≤ (b - a) * f a := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab hf.intervalIntegrable intervalIntegrable_const fun u hu => hf hu.1

lemma lower (hf : Antitone f) (hab : a ≤ b) :
    (b - a) * f b ≤ ∫ u in a..b, f u := by
  simpa using intervalIntegral.integral_mono_on (μ := volume)
    hab intervalIntegrable_const hf.intervalIntegrable fun u hu => hf hu.2

lemma telescope (hf : Antitone f) (a b c : ℝ) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable

/-- A right endpoint bound on each increment pays for the entire integral.
On a mesh of width d, the difference between the upper and lower sums is at
most d times the total drop of f. No continuity of f or ℓ is needed. -/
theorem integral_le_increment (hf : Antitone f) (ℓ : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (y - x) * f y ≤ ℓ y - ℓ x) :
    (∫ u in a..b, f u) ≤ ℓ b - ℓ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hε (f a - f b)
  let P (x y : ℝ) := y ≤ b → (∫ u in x..y, f u) ≤ ℓ y - ℓ x + (f x - f y) * d
  suffices P a b from (this le_rfl).trans (add_le_add le_rfl small.le)
  refine march_trans hd hab ?_ ?_
  · intro x y hx hxy hy hyb
    linarith only [upper hf hxy, h x y hx hxy hyb,
      mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (hf hxy))]
  · intro x y _ hxy left right hyb
    linarith only [left (hxy.trans hyb), right hyb, telescope hf a x y]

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
  have int {g : ℝ → ℝ} (hg : AntitoneOn g (Ici a)) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
      IntervalIntegrable g volume x y :=
    (hg.mono (by
      rw [uIcc_of_le hxy]
      exact fun _ ht => hx.trans ht.1)).intervalIntegrable
  let P (x y : ℝ) := ∀ᶠ i in L, (∫ t in x..y, u i t) - (∫ t in x..y, v i t) ≤
    (f x - f y + (y - x)) * d
  suffices P a b from this.mono fun _ h => h.trans_lt small
  refine march_trans hd hab ?_ ?_
  · intro x y hx hxy width
    filter_upwards [hu, hv, point x y hx hxy _ (lt_add_of_pos_right _ hd)] with i h k gap
    rw [← intervalIntegral.integral_sub (int h hx hxy) (int k hx hxy)]
    have top : (∫ t in x..y, u i t - v i t) ≤ ∫ _ in x..y, f x - f y + d :=
      intervalIntegral.integral_mono_on hxy ((int h hx hxy).sub (int k hx hxy))
        intervalIntegrable_const fun t ht =>
          (sub_le_sub (h hx (hx.trans ht.1) ht.1) (k (hx.trans ht.1) (hx.trans hxy) ht.2)).trans gap
    rw [intervalIntegral.integral_const, smul_eq_mul] at top
    have drop := sub_nonneg.mpr (hf hx (hx.trans hxy) hxy)
    linarith only [top, mul_le_mul_of_nonneg_right width drop]
  · intro x y hx hxy left right
    filter_upwards [hu, hv, left, right] with i h k l r
    rw [← intervalIntegral.integral_add_adjacent_intervals (int h le_rfl hx) (int h hx hxy),
      ← intervalIntegral.integral_add_adjacent_intervals (int k le_rfl hx) (int k hx hxy)]
    linarith only [l, r]

end OAI.NumberTheory.BSD.RADCOM.Darboux
