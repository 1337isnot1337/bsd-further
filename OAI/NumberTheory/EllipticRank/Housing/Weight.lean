/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.Panel
public import OAI.NumberTheory.EllipticRank.Housing.Sums
import Mathlib.Algebra.Order.Group.Indicator

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Stock

variable {d : ℕ} (S : Stock d)

theorem weight_univ : S.weight Set.univ = ∑ᶠ x, (S.place x).payload := by simp [weight]

theorem weight_sum (X : Set S.slot) : S.weight X = ∑ᶠ x : X, (S.place x).payload := by
  rw [finsum_set_coe_eq_finsum_mem (f := fun x => (S.place x).payload)]
  exact finsum_congr fun x => (finsum_eq_indicator_apply _ _ x).symm

theorem weight_const {X : Set S.slot} {c : ℝ} (h : ∀ x ∈ X, (S.place x).payload = c)
    : S.weight X = Nat.card X * c := by
  rw [weight_sum, ← FS.const]
  exact finsum_congr fun x => h _ x.2

end Stock

namespace Fits

variable {e : Env} {S : Stock e.d} (hf : Fits e S) (v : e.Valid)
include hf v

theorem payload_pos (x) : 0 < (S.place x).payload := (hf.cells _).payload_pos v

theorem indicator_nonneg (X : Set S.slot) (x)
    : 0 ≤ X.indicator (fun x => (S.place x).payload) x :=
  Set.indicator_nonneg (fun i _ => (hf.payload_pos v i).le) x

theorem weight_nonneg (X : Set S.slot) : 0 ≤ S.weight X := FS.nonneg (hf.indicator_nonneg v X)

theorem weight_mono : Monotone S.weight := by
  intro X Y h
  apply FS.le
  exact Set.indicator_le_indicator_of_subset h (fun x => (hf.payload_pos v x).le)

theorem weight_cover
    {ι : Type*} [Finite ι] {X : Set S.slot} {Y : ι → Set S.slot} (h : ∀ x ∈ X, ∃ i, x ∈ Y i)
    : S.weight X ≤ ∑ᶠ i, S.weight (Y i) := by
  unfold Stock.weight
  rw [FS.comm]
  apply FS.le
  intro x
  have nonneg (i) := hf.indicator_nonneg v (Y i) x
  refine Set.indicator_apply_le' ?_ (fun _ => FS.nonneg nonneg)
  intro hx
  obtain ⟨i, hi⟩ := h x hx
  simpa only [Set.indicator_of_mem hi] using FS.single_le nonneg i

end Fits
end OAI.NumberTheory.EllipticRank.Housing
