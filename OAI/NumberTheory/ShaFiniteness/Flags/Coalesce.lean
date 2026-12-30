/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.HeckeWeil.AR.Fold
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder

/-!
# Exact midpoint by folding simple flags

For any finite collection of pairs of simple flags there is a
common list of folds (opposite scalar shifts followed by sorting)
that collapses every pair to two copies of its midpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory

variable {X : Type*} [Flags X] {x y : X}

theorem Simple.finite_score
    (hx : Simple x) {D : Set X} {μ : Measure (X → ℝ)} {c : ℝ} (h : ScoreLaw D μ c) (xm : x ∈ D)
    : ∃ S : Finset ℝ, ∀ᵐ ω ∂μ, ω x ∈ S := by
  obtain ⟨g, hg⟩ := hx.levels
  refine ⟨(finite_range g.val).toFinset, ?_⟩
  simpa only [Finite.mem_toFinset] using hg.score_mem h xm

namespace Coalesce
open Fold

/-- The signed score difference after the folds, with the last fold first. -/
private def foldGap : List ℝ → ℝ → ℝ
  | [], d => d
  | r :: l, d => |foldGap l d - 2 * r|

private lemma zero_gaps {S : Set ℝ} (hS : S.Finite) :
    ∃ l, ∀ d ∈ S, foldGap l d = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨[], fun _ h => False.elim h⟩
  | @insert d S _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    -- Fold halfway between zero and the remaining difference for d.
    -- Both land at |2 * r|, which the next fold sends to zero.
    let r := foldGap l d / 4
    refine ⟨|2 * r| / 2 :: r :: l, fun u hu => ?_⟩
    have merged : foldGap (r :: l) u = |2 * r| := by
      rw [foldGap]
      rcases hu with rfl | hu
      · unfold r
        congr 1
        ring
      · rw [hl u hu, zero_sub, abs_neg]
    rw [foldGap, merged, mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero]

private lemma run_gap {D : Set X} {μ : Measure (X → ℝ)} (m : ScoreLaw D μ)
    (hx : x ∈ D) (hy : y ∈ D) (l : List ℝ) :
    let p := run l (x, y)
    p.1 ∈ D ∧ p.2 ∈ D ∧ ∀ᵐ ω ∂μ, ω p.2 - ω p.1 = foldGap l (ω y - ω x) := by
  induction l with
  | nil => exact ⟨hx, hy, Eventually.of_forall fun _ => rfl⟩
  | cons r l ih =>
    obtain ⟨ha, hb, e⟩ := ih
    have u := m.maximal.shift_mem ha r
    have v := m.maximal.shift_mem hb (-r)
    refine ⟨m.maximal.inf_mem u v, m.maximal.sup_mem u v, ?_⟩
    dsimp only [run, step]
    filter_upwards [m.ae_sup u v, m.ae_inf u v, m.ae_shift ha r, m.ae_shift hb (-r), e]
      with ω hsup hinf hua hvb he
    rw [hsup, hinf, hua, hvb, max_sub_min_eq_abs, foldGap, ← he]
    congr 1
    ring

/-- One list of folds carries each of finitely many pairs exactly to its midpoint. -/
theorem exists_run
    {ι : Type*} [Finite ι]
    {a b : ι → X} (ha : ∀ i, Simple (a i)) (hb : ∀ i, Simple (b i))
    : ∃ l, ∀ i, run l (a i, b i) = (halfChord (a i) (b i), halfChord (a i) (b i)) := by
  obtain ⟨g, hg⟩ := exists_common_levels ha
  obtain ⟨k, hk⟩ := exists_common_levels hb
  obtain ⟨l, hl⟩ := zero_gaps ((finite_range k.val).image2 (· - ·) (finite_range g.val))
  refine ⟨l, fun i => ?_⟩
  obtain ⟨D, hD, hx, hy⟩ := exists_maxFlat_pair (a i) (b i)
  obtain ⟨μ, m⟩ := hD.scores
  obtain ⟨hu, hv, e⟩ := run_gap m hx hy l
  have same := m.eq_of_ae hD hv hu (by
    filter_upwards [e, (hg i).score_mem m hx, (hk i).score_mem m hy] with ω he ha hb
    exact sub_eq_zero.mp (he.trans (hl _ (mem_image2_of_mem hb ha))))
  have mid := Fold.mid l (a i, b i)
  rw [same, halfChord_self] at mid
  exact Prod.ext mid (same.trans mid)

theorem exists_run_one (hx : Simple x) (hy : Simple y)
    : ∃ l, run l (x, y) = (halfChord x y, halfChord x y) :=
  (exists_run (fun _ : Unit => hx) (fun _ => hy)).imp fun _ h => h ()

end Coalesce

end OAI.NumberTheory.ShaFiniteness
