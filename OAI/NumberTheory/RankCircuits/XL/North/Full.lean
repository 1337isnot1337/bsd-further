/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! Completeness transfer lemmas for fields with a nonarchimedean absolute value. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

variable {L : Type*} [Field L] (u : AbsoluteValue L ℝ)

/-- Geometric-series completeness. -/
@[expose]
def Total (K : Subfield L) : Prop :=
  ∀ b : ℝ,
    0 < b → b < 1
      → ∀ s : ℕ → L,
        (∀ n, s n ∈ K ∧ u (s (n + 1) - s n) ≤ b ^ n) → ∃ x ∈ K, ∀ n : ℕ, u (x - s n) ≤ b ^ n

/-- Use the ultrametric only when extracting quantitative tail bounds. -/
private lemma total_of_complete {A : Type*} [NormedField A] [IsUltrametricDist A]
    (K : Subfield A) [CompleteSpace K] : Total (NormedField.toAbsoluteValue A) K := by
  intro b hb hb' s hs
  let t (n : ℕ) : K := ⟨s n, (hs n).1⟩
  have ht {n m : ℕ} (hm : m ≥ n) : dist (t m) (t n) ≤ b ^ n := by
    induction m, hm using Nat.le_induction with
    | base => rw [dist_self]; exact pow_nonneg hb.le _
    | succ m hm ih =>
      apply (IsUltrametricDist.dist_triangle_max _ (t m) _).trans
      refine max_le ?_ ih
      rw [dist_eq_norm]
      exact (hs m).2.trans (pow_le_pow_of_le_one hb.le hb'.le hm)
  have hc : CauchySeq t := Metric.cauchySeq_iff'.mpr fun ε he => by
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hb'
    exact ⟨N, fun m hm => (ht hm).trans_lt hN⟩
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,x.2,fun n => ?_⟩
  change ‖x - t n‖ ≤ _
  rw [← dist_eq_norm]
  exact le_of_tendsto (hx.dist tendsto_const_nhds) ((eventually_ge_atTop n).mono fun m hm => ht hm)

theorem total_transfer
    {K : Subfield L} (hu : IsNonarchimedean u)
    (ht : letI := u.toNormedField; CompleteSpace K) (hn : ∃ x ∈ K, 1 < u x)
    : (∀ [Algebra.IsAlgebraic K L] (g : Gal(L/K)) (x : L), u (g x) = u x)
      ∧ (∀ (F : IntermediateField K L) [FiniteDimensional K F], Total u F.toSubfield) := by
  let := u.toNormedField
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hu
  have : CompleteSpace K := ht
  obtain ⟨x, hx, h⟩ := hn
  let : NontriviallyNormedField K := ⟨⟨⟨x, hx⟩, h⟩⟩
  let : NormedAlgebra K L := {
    (inferInstance : Algebra K L) with
    norm_smul_le := fun _ _ => (norm_mul _ _).le
  }
  constructor
  · intro _ g y
    change ‖g y‖ = ‖y‖
    simpa only [NormedAlgebra.norm_eq_spectralNorm K] using (spectralNorm_eq_of_equiv g y).symm
  · intro F _
    have : CompleteSpace F.toSubfield := FiniteDimensional.complete K F
    exact total_of_complete F.toSubfield
