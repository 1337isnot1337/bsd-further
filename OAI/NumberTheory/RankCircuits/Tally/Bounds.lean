/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Tally.Basic
public import OAI.NumberTheory.RankCircuits.Trop

/-!
# Bounds principle for sums

Lift inequalities, including approximate ones.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tally

open Growth
open Summator (Valid mass)

universe u v
variable {K : Type u} [Field K] [LinearOrder K] {ι : Sort v}

/-- A sum operator for which every valid function is, somewhere,
at least its average. `Q` can ask that "somewhere" be in a good set.
Two slots (`full` true/false, see `Ascend`).
-/
class Attains (S : (ι → K) → K) [Summator S] (full : Bool)
    (Q : outParam ((ι → Prop) → Prop)) : Prop where
  sure {p} : (∀ i, p i) → Q p
  bound {p f} : Q p → Valid S f →
    (mass S = 0 ∧ S f = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f ≤ mass S * f i)

namespace Attains

variable (S : (ι → K) → K) [Summator S] (full : Bool)
  {Q : (ι → Prop) → Prop} [t : Attains S full Q]
include t
variable {p : ι → Prop} {f g : ι → K}

theorem diff (h : Q p) (hf : Valid S f) (hg : Valid S g) :
    (mass S = 0 ∧ S f - S g = 0) ∨
    (0 < mass S ∧ ∃ i, p i ∧ S f - S g ≤ mass S * (f i - g i)) := by
  have k := Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  rw [← k.eq]
  exact t.bound h k.valid

variable [IsStrictOrderedRing K]

/-- Compare the absolute sum of `f` with the sum of `g` at one index.
Choose the sign of `f` from its sum. This avoids assuming that `|f|` is valid. -/
theorem abs_sub_bound {x y : K} (h : Q p) (hf : Sums S f x) (hg : Sums S g y) :
    |x| = y ∨ ∃ i, p i ∧ |x| - y ≤ mass S * (|f i| - g i) := by
  obtain ⟨u, hu, upper⟩ : ∃ u, Sums S u |x| ∧ ∀ i, u i ≤ |f i| := by
    rcases abs_choice x with pos | neg
    · rw [pos]
      exact ⟨f, hf, fun i => le_abs_self _⟩
    · rw [neg]
      exact ⟨fun i => -f i, Sums.neg S hf, fun i => neg_le_abs _⟩
  have excess := Sums.sub S hu hg
  rcases t.bound h excess.valid with zero | ⟨m, i, hi, bound⟩
  · exact .inl (sub_eq_zero.mp (excess.eq.symm.trans zero.2))
  · rw [excess.eq] at bound
    have le := sub_le_sub (upper i) (le_refl (g i))
    exact .inr ⟨i, hi, bound.trans (mul_le_mul_of_nonneg_left le m.le)⟩

/-- A nonzero sum has a witness for its absolute value. -/
theorem abs_bound {x : K} (h : Q p) (hf : Sums S f x) :
    x = 0 ∨ ∃ i, p i ∧ |x| ≤ mass S * |f i| := by
  simpa only [abs_eq_zero, sub_zero] using abs_sub_bound S full h hf (Sums.zero S)

/-- Test the difference at one index, chosen for the larger of the two sums. -/
theorem abs_diff (h : Q p) (hf : Valid S f) (hg : Valid S g) :
    S f = S g ∨ ∃ i, p i ∧ |S f - S g| ≤ mass S * |f i - g i| := by
  have sub := Sums.sub S (Sums.self S f hf) (Sums.self S g hg)
  exact (abs_bound S full h sub).imp_left sub_eq_zero.mp

theorem le (h : Q p) (hf : Valid S f) (hg : Valid S g) (r : ∀ i, p i → f i ≤ g i) :
    S f ≤ S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · trop only [k]
  · trop only [e,k,r i hi]

instance (priority := low) : Ascend S (· ≤ ·) full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := le S full h hf hg fun _ e => e

instance (priority := low) : Ascend S Eq full where
  Along := Q
  surely := t.sure
  lift _ {_ _} hf hg h := by
    rcases abs_diff S full h hf hg with eq | ⟨i, hi, bound⟩
    · exact eq
    · simpa only [hi, sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] using bound

theorem ale {s} (h : Q p) (hf : Valid S f) (hg : Valid S g)
    (small : mass S ≼ₐ[s] 1) (r : ∀ i, p i → f i ≤ₐ[s] g i) :
    S f ≤ₐ[s] S g := by
  rcases diff S full h hf hg with k | ⟨e,i,hi,k⟩
  · trop only [k]
  · trop only [e,small,k,r i hi]

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostLE s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h := ale S full h hf hg (d.eq_mass ▸ small) fun _ e => e

instance (priority := low) (s) {m} [d : Display S m] : Ascend S (AlmostEq s) full where
  Side := m ≼ₐ[s] 1
  Along := Q
  surely := t.sure
  lift small {_ _} hf hg h := by
    have mass_bound : mass S ≼ₐ[s] 1 := d.eq_mass ▸ small
    rcases abs_diff S full h hf hg with eq | ⟨i, hi, bound⟩
    · rw [eq]
      exact AlmostEq.refl _
    · trop only [mass_bound, hi, bound]

end Attains
end OAI.NumberTheory.RankCircuits.Tally
