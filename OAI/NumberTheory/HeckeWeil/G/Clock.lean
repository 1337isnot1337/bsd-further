/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Reset

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Conic W] [Blocks W]
variable {A : F}

/-- Permuting the first of two clock readings leaves the
constant array on `y` fixed. Opposite readings give the ray through `D`. -/
def Clocked (D y : W A) : Prop :=
  ∃ p : ℝ → ℝ → W A,
    (∀ a b s, p (a + s) (b + s) = shift (p a b) s) ∧
    (∀ t, 0 ≤ t → p t (-t) = dil t D) ∧
    ∀ (I : Slots) (e : Equiv.Perm I) (f : I → ℝ),
      ∃ g : F.copy I ▣ A ⟶ᵍ F.copy I ▣ A,
        g ▷ᵍ (0 ⊗ᵍ y) = (0 ⊗ᵍ y) ∧
        g ▷ᵍ stack I (fun i => anchor (f i)) =
          stack I (fun i => p (f (e i)) (f i))

variable {P : Type} {ν : P → ℝ} {S : Bare ν}

/-- A bound against every test. -/
def FeeBound (T : Tests S) (s : Finset P) {A} (x : S.X A) (a : ℝ) : Prop :=
  ∀ ⦃m z⦄, T.test m z → S.fee s x m z ≤ a

/-- Stable bound against every test after adjoining a clock. -/
def ChargeBound (T : Tests S) (s : Finset P) {A} (x : S.X A) (a : ℝ) : Prop :=
  ∀ I : Slots, FeeBound T s (S.X.o (S.F.copy I) ⊗ᵍ x) a

/-- Tangency condition. -/
def Touch {X : Type*} [Cone X] (D x y : X) : Prop :=
  Tendsto (fun t => dist (cadd (dil t D) x) (cadd (dil t D) y)) atTop (𝓝 0)

end OAI.NumberTheory.HeckeWeil.G
