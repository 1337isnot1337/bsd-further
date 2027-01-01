/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Project
import OAI.NumberTheory.ContextComparison

/-!
# Changes of information including movement

Costs robust to arbitrary additional information add when merging
signals. Apply to movement, erasure and monotonicity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K X Y : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y]

/-- Cost for changing information, allowing arbitrary other information. -/
def Change (p : Book E K) (V W : View E X) (c : ℝ) : Prop :=
  ∀ (B : View E X) (T : X → K), p.vval (W ⊔ B) T ≤ p.vval (V ⊔ B) T + ↑c

namespace Change

variable {V W V' W' : View E X} {c c' : ℝ}
omit [NormedAddCommGroup E]

lemma bound (h : Change p V W c) (T) : p.vval W T ≤ p.vval V T + ↑c := by simpa using h ⊥ T

lemma refl (p : Book E K) (V : View E X) : Change p V V 0 := fun _ _ => by simp

lemma sup (h : Change p V W c) (h' : Change p V' W' c') :
    Change p (V ⊔ V') (W ⊔ W') (c + c') := by
  let R (A D : View E X) (r : ℝ) := ∀ T, p.vval D T ≤ p.vval A T + ↑r
  have trans : ∀ {A D F r t}, R A D r → R D F t → R A F (r + t) := by
    intro A D F r t first second T
    rw [WithBot.coe_add, ← add_assoc]
    exact (second T).trans (add_le_add (first T) le_rfl)
  exact ContextComparison.sup R trans h h'

lemma finset_sup {I : Type} (s : Finset I) (v w : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ s, Change p (v i) (w i) (r i)) :
    Change p (s.sup v) (s.sup w) (∑ i ∈ s, r i) :=
  ContextComparison.sup_sum_rel (R := Change p) (refl p ⊥) sup h

end Change

namespace Rules

variable (h : Rules C p)
include h

lemma change_copy (a b : E) (f : X → Y) :
    Change p (View.copy a f) (View.copy b f) (dist a b * Real.log (Nat.card Y)) := by
  intro B T
  have e d : p.vval (View.copy d f ⊔ B) T = p.val ((Layout.atom d Y).prod B.layout)
      (View.push (fun x => (f x, B.encode x)) T) :=
    h.vval_encode _ (by simp) T
  rw [e, e]; exact h.move ..

lemma drop (V : View E X) : Change p V ⊥ 0 := by
  intro B T
  rw [bot_sup_eq, WithBot.coe_zero, add_zero]
  exact h.vmono le_sup_right T

end Rules

variable {S : Type}

/-- Log leg alphabet size at one site. -/
def logLeg (V : View S X) (a : S) : ℝ := Real.log (Nat.card (Quotient (V.setoid a)))

/-- Distance-times-log-alphabet movement charge. -/
def freight (V : View S X) (f g : S → E) : ℝ :=
  ∑ a ∈ V.finite_supp.toFinset, dist (f a) (g a) * logLeg V a

omit [NormedAddCommGroup E] [Finite X] in
lemma map_signals (V : View S X) (f : S → E) :
    V.map f = V.finite_supp.toFinset.sup (fun a => View.copy (f a) (Quotient.mk (V.setoid a))) := by
  ext b x y
  rw [View.rel_map, View.rel_finset_sup]
  exact ⟨fun h a _ e => Quotient.sound (h a e.symm), fun h a e => by
    by_cases ha : a ∈ V.supp
    · exact Quotient.exact (h a (V.finite_supp.mem_toFinset.mpr ha) e.symm)
    · exact V.rel_of_notMem ha ..⟩

end OAI.NumberTheory.HeckeWeil.T
