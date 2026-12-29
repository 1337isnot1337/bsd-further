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

/-- One list of folds carries each of finitely many pairs exactly to its midpoint. -/
theorem exists_run
    {ι : Type*} [Finite ι]
    {a b : ι → X} (ha : ∀ i, Simple (a i)) (hb : ∀ i, Simple (b i))
    : ∃ l, ∀ i, run l (a i, b i) = (halfChord (a i) (b i), halfChord (a i) (b i)) := by
  classical
  let := Fintype.ofFinite ι
  choose D hD hx hy using fun i => exists_maxFlat_pair (a i) (b i)
  choose μ law using fun i => (hD i).scores
  let p (l : List ℝ) (i : ι) := run l (a i, b i)
  let covers (l : List ℝ) (S : Finset ℝ) := ∀ i,
    (p l i).1 ∈ D i ∧ (p l i).2 ∈ D i ∧
      ∀ᵐ ω ∂μ i, ω (p l i).2 - ω (p l i).1 ∈ S
  have init : ∃ S, ∃ l, covers l S := by
    choose A hA using fun i => (ha i).finite_score (law i) (hx i)
    choose B hB using fun i => (hb i).finite_score (law i) (hy i)
    refine ⟨Finset.univ.biUnion fun i => Finset.image₂ (· - ·) (B i) (A i),
      [], fun i => ⟨hx i, hy i, ?_⟩⟩
    filter_upwards [hA i, hB i] with ω u v
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image₂_of_mem v u⟩
  obtain ⟨S, ⟨l, hl⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun S => ∃ l, covers l S) Finset.card init
  let f (r d : ℝ) := |d - 2 * r|
  have fold (r : ℝ) : covers (r :: l) (S.image (f r)) := by
    intro i
    obtain ⟨a', b', e⟩ := hl i
    have u := (hD i).shift_mem a' r
    have v := (hD i).shift_mem b' (-r)
    refine ⟨(hD i).inf_mem u v, (hD i).sup_mem u v, ?_⟩
    dsimp only [p, run, step] at a' b' u v ⊢
    filter_upwards [(law i).ae_sup u v, (law i).ae_inf u v,
      (law i).ae_shift a' r, (law i).ae_shift b' (-r), e] with ω h₁ h₂ h₃ h₄ hω
    rw [h₁, h₂, h₃, h₄, max_sub_min_eq_abs]
    exact Finset.mem_image.mpr ⟨_, hω, by unfold f; congr 1; ring⟩
  -- Each fold is injective on a smallest spectrum, but any two values can be merged.
  have small : S.card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun {u v} hu hv => ?_
    let r := (u + v) / 4
    have eq := Finset.card_image_le.antisymm (hmin ⟨_, fold r⟩ Finset.card_image_le)
    apply Finset.card_image_iff.mp eq hu hv
    exact abs_eq_abs.mpr (.inr (by unfold r; ring))
  obtain ⟨d, hd⟩ := Finset.card_le_one_iff_subset_singleton.mp small
  refine ⟨d / 2 :: l, fun i => ?_⟩
  obtain ⟨a', b', e⟩ := fold (d / 2) i
  have same := (law i).eq_of_ae (hD i) b' a' (by
    filter_upwards [e] with ω he
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp he
    rw [← sub_eq_zero, ← hz', Finset.mem_singleton.mp (hd hz)]
    simp [f, two_mul])
  have mid := Fold.mid (d / 2 :: l) (a i, b i)
  unfold p at same
  rw [same, halfChord_self] at mid
  exact Prod.ext mid (same.trans mid)

theorem exists_run_one (hx : Simple x) (hy : Simple y)
    : ∃ l, run l (x, y) = (halfChord x y, halfChord x y) :=
  (exists_run (fun _ : Unit => hx) (fun _ => hy)).imp fun _ h => h ()

end Coalesce

end OAI.NumberTheory.ShaFiniteness
