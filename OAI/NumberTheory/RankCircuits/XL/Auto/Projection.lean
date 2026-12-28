/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Discard
public import Mathlib.LinearAlgebra.Projection

/-!
# Splitting tail localization on locally finite modules

For each prime q write D for the Hecke deviation at q. On a finite stable
submodule the orbit under D eventually repeats. For a sufficiently large
period n, D^n x is periodic and x - D^n x is killed by a power of D.
The span of vectors periodic at infinitely many primes gives a complement
to the vectors killed by powers at all but finitely many primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
variable (p : Primes) (t : Primes → ℤ_[p])
variable
  {X Y : Type*} [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]

variable {p}

private lemma cut_exists {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    {q : Primes} (h : ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ n : ℕ, cutOp p t q n x ∈ U ∧ nilAt p t q (cutOp p t q n x) ∧
      returnsAt p t q (x - cutOp p t q n x) := by
  let D : Module.End ℤ_[p] X := deviation p t q
  have dx (i : ℕ) : (D ^ i) x ∈ U := by
    induction i with
    | zero => simpa
    | succ _ j =>
      rw [pow_succ', Module.End.mul_apply]
      exact U.sub_mem (h _ j) (U.smul_mem _ j)
  -- Pick a value that occurs arbitrarily late in the orbit.
  have orbit : ∃ᶠ i : ℕ in atTop, ∃ y ∈ (U : Set X), (D ^ i) x = y :=
    Frequently.of_forall fun i => ⟨_, dx i, rfl⟩
  obtain ⟨y, _, often⟩ := finite.frequently_exists.mp orbit
  obtain ⟨i, hi⟩ := often.exists
  have ret : returnsAt p t q y := by
    apply frequently_atTop.mpr
    intro k
    obtain ⟨j, hj, e⟩ := frequently_atTop.mp often (k + i)
    refine ⟨j - i, by omega, ?_⟩
    change (D ^ (j - i)) y = y
    rw [← hi, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), e, hi]
  obtain ⟨n, hn, le⟩ := (Filter.Frequently.and_eventually ret (eventually_ge_atTop i)).exists
  refine ⟨n, U.sub_mem m (dx n), ⟨i, ?_⟩, ?_⟩
  · rw [cutOp_apply, map_sub, ← Module.End.mul_apply, ← pow_add, add_comm i n,
      pow_add, Module.End.mul_apply, hi, hn, sub_self]
  · rw [cutOp_apply, sub_sub_cancel]
    -- Every later point of the orbit has the same return times as y.
    have later : (D ^ n) x = (D ^ (n - i)) y := by
      rw [← hi, ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel le]
    change returnsAt p t q ((D ^ n) x)
    rw [later]
    apply Filter.Frequently.mono ret
    intro k hk
    change (D ^ k) _ = _
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hk]

lemma exists_local_mem {U : Submodule ℤ_[p] X} (finite : (U : Set X).Finite)
    (h : ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U) {x : X} (m : x ∈ U) :
    ∃ y ∈ U, Localized p t y ∧ x - y ∈ periodicSpan p t X := by
  let S := {y | y ∈ U ∧ x - y ∈ periodicSpan p t X}
  let f (y : X) := {q | nilAt p t q y}
  have fin : S.Finite := finite.subset (fun _ e => e.1)
  obtain ⟨y,⟨my,dy⟩,max⟩ := fin.exists_maximalFor f S ⟨x, m, by
    rw [sub_self]
    exact Submodule.zero_mem _⟩
  refine ⟨y,my,?_,dy⟩
  by_contra hy
  have : Finite U := finite
  have often : ∃ᶠ q in cofinite, ¬ nilAt p t q y := not_eventually.mp hy
  -- The same improvement occurs at infinitely many primes, so the
  -- difference from y is itself a generator of the periodic span.
  have w : ∃ᶠ q in cofinite, ∃ z : U, q ∉ f y ∧ q ∈ f z ∧ f y ⊆ f z ∧
      returnsAt p t q (y - z) := by
    refine (often.and_eventually h).mono ?_
    rintro q ⟨bad, stable⟩
    obtain ⟨n, mem, nil, ret⟩ := cut_exists t finite stable my
    refine ⟨⟨_, mem⟩, bad, nil, ?_, ret⟩
    exact fun l hl => nilAt.map hl _ (cutOp_hec p t q n l)
  obtain ⟨z, hz⟩ := frequently_exists.mp w
  have diff : y - z ∈ periodicSpan p t X :=
    Submodule.subset_span (hz.mono fun _ hq => hq.2.2.2)
  have mz : (z : X) ∈ S := ⟨z.property, by
    simpa using (periodicSpan p t X).add_mem dy diff⟩
  obtain ⟨q, bad, good, larger, _⟩ := hz.exists
  exact bad (max mz larger good)

variable (p X) in
/-- Locally finite for cofinite Hecke algebra. -/
class TailFinite : Prop where
  window (x : X)
    : ∃ U : Submodule ℤ_[p] X, x ∈ U ∧ (U : Set X).Finite ∧ ∀ᶠ q in cofinite, ∀ x ∈ U, Hec q x ∈ U

variable [TailFinite p X]

lemma local_compl_periodic :
    IsCompl (localSpace p t X) (periodicSpan p t X) := by
  refine ⟨local_disjoint_periodic, codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr ?_)⟩
  intro x
  obtain ⟨_, m, finite, stable⟩ := TailFinite.window (p := p) x
  obtain ⟨y, _, hy, diff⟩ := exists_local_mem t finite stable m
  have mem : y ∈ localSpace p t X := hy
  simpa using Submodule.add_mem_sup mem diff

variable (p) in
/-- Projection onto the localized submodule along the periodic span. -/
def proj : Module.End ℤ_[p] X :=
  (localSpace p t X).projection (periodicSpan p t X) (local_compl_periodic t)

lemma proj_local (x : X) : Localized p t (proj p t x) :=
  Submodule.projection_apply_mem (local_compl_periodic t) x

lemma sub_proj_mem (x : X) : x - proj p t x ∈ periodicSpan p t X :=
  Submodule.sub_projection_mem (local_compl_periodic t) x

variable {t}

lemma Localized.proj_eq {x : X} (h : Localized p t x) : proj p t x = x :=
  Submodule.projection_apply_of_mem_left (local_compl_periodic t) h

variable (t) in
lemma proj_shift [AdSmooth X] (g : GA) (x : X) :
    proj p t (g • x) = g • proj p t x := by
  have zero : proj p t (g • (x - proj p t x)) = 0 :=
    Submodule.projection_apply_of_mem_right (local_compl_periodic t)
      (periodicSpan_shift (sub_proj_mem t x) g)
  rw [smul_sub, map_sub, ((proj_local t x).shift g).proj_eq] at zero
  exact sub_eq_zero.mp zero

variable {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]

lemma map_proj_of_local (f : F) (m : ∀ (g : GA) x, f (g • x) = g • f x)
    (x : X) (h : Localized p t (f x)) :
    f (proj p t x) = f x := by
  symm
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp local_disjoint_periodic _ (h.sub ((proj_local t x).map f m))
  rw [← map_sub]
  exact periodicSpan_map (sub_proj_mem t x) f fun _ =>
    Eventually.of_forall fun q ret => ret.map f (map_Hec q f m)

end OAI.NumberTheory.RankCircuits.XL.Auto
