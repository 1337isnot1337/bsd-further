/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Integral

def value (s : ℝ) (p : Pair) := p.x + s * (p.d + 1)
def B (A : Set Pair) (s : ℝ) := sInf (value s '' A)

variable {A T : Set Pair} {x d y e s K z t : ℝ}

/-- The information supplied at each site, including a witness for the upper bound. -/
abbrev Budget (A : Set Pair) (x d : ℝ) :=
  (∀ p ∈ A, 0 ≤ p.x ∧ -1 ≤ p.d) ∧ ∃ p ∈ A, p.x ≤ x ∧ p.d ≤ d

namespace Budget

variable (h : Budget A x d)
include h

lemma ne : A.Nonempty := ⟨_, h.2.choose_spec.1⟩

lemma inf (hb : ∀ p ∈ A, y ≤ value s p) : y ≤ B A s :=
  le_csInf (h.ne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hb p hp)

lemma lower (hs : 0 ≤ s) : 0 ∈ lowerBounds (value s '' A) := by
  rintro _ ⟨p, hp, rfl⟩
  exact add_nonneg (h.1 p hp).1 (mul_nonneg hs (by linarith [(h.1 p hp).2]))

lemma nonneg (hs : 0 ≤ s) : 0 ≤ B A s :=
  le_csInf (h.ne.image _) fun _ hp => h.lower hs hp

lemma use (hs : 0 ≤ s) {p : Pair} (hp : p ∈ A) : B A s ≤ value s p :=
  csInf_le ⟨0, h.lower hs⟩ ⟨p, hp, rfl⟩

lemma upper (hs : 0 ≤ s) : B A s ≤ x + s * (d + 1) := by
  obtain ⟨p, hp, hx, hd⟩ := h.2
  exact (h.use hs hp).trans (by unfold value; gcongr)

lemma mono (hs : 0 ≤ s) (ht : s ≤ t) : B A s ≤ B A t := by
  refine h.inf fun p hp => (h.use hs hp).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (by linarith [(h.1 p hp).2]))

end Budget

/-- At scale t² the fee for quadrupling the scale is at most 32 K t.
This is exactly the increment of a linear potential when t doubles. -/
def margin (K z : ℝ) (A : Set Pair) (t : ℝ) := (1 - z) * (B A (t ^ 2) - 32 * K * t)

/-- Scalarize both outputs, charging three copies of the low input for the extra scale. -/
lemma exchange (a : Budget A x d) (b : Budget T y e)
    (ht : 0 < t) (htz : t ≤ z) (hz : z < 1) (hk : 1 ≤ K)
    (ex : ∀ h ∈ A, ∀ l ∈ T,
      ∃ h' ∈ A, ∃ l' ∈ T, ∃ u, Exchange (K * log (8 / (z * t ^ 2))) (z * t ^ 2) h l h' l' u) :
    margin K z A (2 * t) - margin K z A t ≤
      B T ((1 - z) * (2 * t) ^ 2) - B T ((1 - z) * t ^ 2) := by
  have zp := ht.trans_le htz
  have h₁ := sub_nonneg.mpr hz.le
  have h₅ : 0 ≤ 5 - z := by linarith
  have fee : K * log (8 / (z * t ^ 2)) * t ≤ 6 * K := by
    have r : 8 / (z * t ^ 2) ≤ (2 / t) ^ 3 := by
      rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, pow_succ' t 2]
      gcongr
    have q := log_le_log (by positivity) r
    rw [log_pow] at q
    push_cast at q
    rw [mul_assoc, mul_comm 6]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← le_div_iff₀ ht, show 6 / t = 3 * (2 / t) by ring]
    linarith [log_le_sub_one_of_pos (show 0 < 2 / t by positivity)]
  rw [le_sub_iff_add_le]
  apply b.inf
  intro l hl
  have main : B A ((2 * t) ^ 2) + B T ((1 - z) * t ^ 2) ≤
      B A (t ^ 2) + value ((4 - z) * t ^ 2) l + 32 * K * t := by
    rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
    apply a.inf
    intro h hh
    obtain ⟨h', hh', l', hl', _, u⟩ := ex h hh l hl
    have room : z * t ≤ 2 * K + 6 * z * K := by nlinarith
    have ah := a.use (sq_nonneg (2 * t)) hh'
    have bl := b.use (by positivity : 0 ≤ (1 - z) * t ^ 2) hl'
    unfold value at ah bl ⊢
    linear_combination ah + bl + u.cost + 3 * t ^ 2 * u.copy + t ^ 2 * u.shiftH +
      (1 - z) * t ^ 2 * u.shiftL + (5 - z) * t * fee + t * room
  have extra := b.use (by positivity : 0 ≤ (1 - z) * t ^ 2) hl
  unfold value at main extra ⊢
  unfold margin
  linear_combination (1 - z) * main + z * extra
