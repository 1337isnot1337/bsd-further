/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sensor
public import Mathlib.LinearAlgebra.Eigenspace.Pi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

section Linear

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

/-- No two-term Jordan obstruction. -/
def Trim (f : End L M) (S : Submodule L M) : Prop :=
  ∀ (a : L) (x y : M), x ∈ S → y ∈ S → f x - a • x = y → f y = a • y → y = 0

/-- On an invariant subspace of `S`, `Trim` reduces every generalized eigenvector
to an eigenvector equation with the same scalar. -/
private lemma Trim.of_pow {f : End L M} {S P : Submodule L M}
    (ht : Trim f S) (hPS : P ≤ S) (hf : ∀ x ∈ P, f x ∈ P)
    {a : L} {x : P} {k : ℕ} (hk : ((f.restrict hf - a • 1) ^ k) x = 0) :
    f x = a • (x : M) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    rw [pow_succ, End.mul_apply] at hk
    let y := (f.restrict hf - a • 1) x
    exact sub_eq_zero.mp (ht a x y (hPS x.property) (hPS y.property) rfl (ih hk))

lemma diagonalize [IsAlgClosed L] {ι : Type*} (D : ι → End L M) {S P C : Submodule L M}
    (ht : ∀ i, Trim (D i) S)
    (hc : ∀ i j, Commute (D i) (D j)) (he : ∀ x ∈ S, (∀ i, ∃ a : L, D i x = a • x) → x ∈ C)
    (hfg : P.FG) (hPS : P ≤ S) (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) :
    P ≤ C := by
  have := Module.Finite.of_fg hfg
  let F (i : ι) : End L P := (D i).restrict (hP i)
  have span : ⨆ a : ι → L, ⨅ i, (F i).maxGenEigenspace (a i) = ⊤ :=
    End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute F
      (fun i j _ => LinearMap.restrict_commute (hc i j) (hP i) (hP j))
      (fun i => (F i).iSup_maxGenEigenspace_eq_top)
  suffices h : (⊤ : Submodule L P) ≤ C.comap P.subtype from
    fun x hx => @h ⟨x, hx⟩ Submodule.mem_top
  rw [← span]
  refine iSup_le fun a x hx => he x (hPS x.property) fun i => ?_
  obtain ⟨k, hk⟩ := (End.mem_iInf_maxGenEigenspace_iff F a x).mp hx i
  exact ⟨a i, (ht i).of_pow hPS (hP i) hk⟩

end Linear

section Wave

variable
  {R L M : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M]
  [TopologicalSpace R] [TopologicalSpace L] [CompactSpace R] [ContinuousSMul R L] [ContinuousAdd L]
  [T1Space L] [IsAlgClosed L]
  {S : Submodule R M} {ι : Type*} {D : ι → End R M}

/-- Linear spanning by simultaneous eigen-waves. `A` will be a Frobenius test set. -/
lemma Sense.spectral (hS : Sense S)
    (hc : ∀ i j, Commute (D i) (D j)) (hd : ∀ i, ∀ x ∈ S, D i x ∈ S)
    (A : Set ι) (ht : ∀ i ∈ A, Trim (Wave.act L (D i)) (Wave.over L S))
    (ha : ∀ i (xs : Finset M), (∀ v ∈ xs, v ∈ S) →
      ∃ j ∈ A, ∀ v ∈ xs, D j v = D i v)
    (C : Submodule L (Wave R L M))
    (he : ∀ (x : Wave R L M) (a : ι → L), x ∈ Wave.over L S → x ≠ 0 →
        (∀ i, Wave.act L (D i) x = a i • x) → x ∈ C) :
    Wave.over L S ≤ C := by
  intro x hx
  obtain ⟨P, hfg, hxP, hPS, hP⟩ := hS.finite_orbit hx

  refine diagonalize (C := C) (fun i : A => Wave.act L (D i.1)) (fun i => ht _ i.2)
    (fun i j => (hc i.1 j.1).map _) ?_ (Module.Finite.iff_fg.mp hfg) hPS
    (fun i => hP _ (hd i.1)) hxP
  intro y hy hay
  by_cases hz : y = 0
  · rw [hz]; exact C.zero_mem
  have hall (i) : ∃ a : L, a • y = Wave.act L (D i) y := by
    refine Submodule.mem_span_singleton.mp (hS.closure hy (hd i) fun xs hxs => ?_)
    obtain ⟨j, hj, hji⟩ := ha i xs hxs
    obtain ⟨a, haj⟩ := hay ⟨j, hj⟩
    exact ⟨D j, hd j, hji, Submodule.mem_span_singleton.mpr ⟨a, haj.symm⟩⟩
  choose a ha' using hall
  exact he y a hy hz fun i => (ha' i).symm

end Wave
