/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Testable
public import OAI.NumberTheory.HeckeWeil.G.Height
public import OAI.NumberTheory.HeckeWeil.G.ResetProof

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Resetting a stage -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ}

namespace Feasible

variable {S : Bare ν} {T : Tests S} {q : Quotes S}
variable (hq : Feasible T q)

/-- Reset at a feasible family. -/
@[implicit_reducible]
def reset (_hq : Feasible T q) : Stage ν where
  toBare := S
  h := _hq.exists_height.choose
  isHeight := _hq.exists_height.choose_spec.1

lemma witnessed : Witnessed T hq.reset.h :=
  hq.exists_height.choose_spec.2.1

lemma robust : Robust hq.reset :=
  Witnessed.robust hq.reset T hq.witnessed

lemma reset_le {A : S.F} {x : S.X A} {a : ℝ} (hx : q x a) :
    hq.reset.h x ≤ ↑a :=
  hq.exists_height.choose_spec.2.2 hx

lemma reset_le_wt {A : S.F} {x : S.X A} {c : WithTop ℝ}
    (h : ∀ a : ℝ, c = a → q x a) :
    hq.reset.h x ≤ c := by
  cases c with
  | top => exact le_top
  | coe a => exact hq.reset_le (h a rfl)

end Feasible

namespace Stage

variable (S : Stage ν)

def quotes : Quotes S.toBare := fun x a => S.h x ≤ ↑a

lemma feasible : Feasible S.tests S.quotes where
  zero _ := S.h_zero.le
  ticks A I f := (Bare.Testable.height (.stack I (fun _ => .anchor ..)) S.isHeight).le
  ten := by
    intro _ _ _ _ _ _ hx hy
    rw [quotes, S.h_ten, WithTop.coe_add]
    exact add_le_add hx hy
  fee_le := by
    rintro _ x _ hx s - _ _ ⟨hm, rfl⟩
    exact WithTop.coe_le_coe.mp ((S.arith.fee s x _ (hm.height S.isHeight)).trans hx)

/-- Reset a stage, quoting all its finite heights, with minimal tests. -/
@[implicit_reducible]
def reset : Stage ν := S.feasible.reset

lemma reset_le {A : S.F} (x : S.X A) : S.reset.h x ≤ S.h x :=
  S.feasible.reset_le_wt (fun _ e => e.le)

lemma reset_robust : Robust S.reset := S.feasible.robust

end OAI.NumberTheory.HeckeWeil.G.Stage
