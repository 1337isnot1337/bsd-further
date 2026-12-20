/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Gibbs

/-!
# Broadcast from shared site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

lemma mem_of_indicator_ne {X : Type} {B : Set X} {T : X → K} {x}
    (h : B.indicator T x ≠ 0) : x ∈ B ∧ T x ≠ 0 := by
  simpa [Set.indicator] using h

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X]
variable {V : View E X} {s : X → ℝ} {u z : Finset E} {a : E} {T : X → K} {f : X → I}

/-- Label locally known on support. -/
def Known (V : View E X) (T : X → K) (f : X → I) (a : E) : Prop :=
  ∀ x y, T x ≠ 0 → T y ≠ 0 → V.rel a x y → f x = f y

/-- Prices on label fibers. -/
def lots (V : View E X) (s : X → ℝ) (T : X → K) (f : X → I) (i : I) :=
  P.score V s ({x | f x = i}.indicator T)

lemma lots_direct [Fintype I] (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    (kn : ∀ a ∈ u, Known V T f a) :
    P.score V s T = soft (width u + C.c) (P.lots V s T f) := by
  unfold lots
  rw [← P.sc_direct hu hv hs, sum_bucket]
  intro a ha i j x y e hx hy
  replace hx : f x = i ∧ _ := (without_expected_type mem_of_indicator_ne hx)
  replace hy : f y = j ∧ _ := (without_expected_type mem_of_indicator_ne hy)
  exact hx.1.symm.trans ((kn a ha _ _ hx.2 hy.2 e).trans hy.1)

end Price

end OAI.NumberTheory.HeckeWeil.T
