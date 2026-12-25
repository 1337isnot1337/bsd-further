/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Project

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
  intro B T
  rw [WithBot.coe_add, ← add_assoc, sup_assoc V]
  refine le_trans ?_ (add_le_add (h _ T) le_rfl)
  rw [sup_assoc W, sup_left_comm W W', sup_left_comm W V']
  exact h' ..

lemma finset_sup {I : Type} (s : Finset I) (v w : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ s, Change p (v i) (w i) (r i)) :
    Change p (s.sup v) (s.sup w) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using refl p ⊥
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (h i (by simp)).sup (ih (fun j hj => h j (by simp [hj])))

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

namespace Rules

variable (h : Rules C p)
include h

lemma change_map (V : View S X) (f g : S → E) :
    Change p (V.map f) (V.map g) (freight V f g) := by
  rw [map_signals V f, map_signals V g]
  unfold freight logLeg
  exact Change.finset_sup _ _ _ _ (fun a _ => h.change_copy _ _ _)

lemma vmove (V : View S X) (f g : S → E) (T) :
    p.vval (V.map g) T ≤ p.vval (V.map f) T + ↑(freight V f g) :=
  (h.change_map V f g).bound _

lemma map_move (L : Layout S X) (f g : S → E) (T) :
    p.val (L.map g) T ≤ p.val (L.map f) T + ↑(freight L.view f g) := by
  rw [← h.vval_view, ← h.vval_view]; exact h.vmove L.view f g T

lemma upper (L : Layout E X) (T) :
    p.val L T ≤ C.mass T + ↑(freight L.view (fun _ => 0) id) := by
  have hm := h.map_move L (fun _ => 0) id T
  have e : L.map (fun _ => 0) = Layout.atom (0 : E) X := by
    ext a x y
    exact ⟨fun r e => L.separate (fun _ => r _ e.symm), fun r _ e =>
      (r e.symm).symm ▸ L.refl ..⟩
  rw [Layout.map_id, e] at hm
  exact hm.trans (add_le_add (h.atom_upper ..) le_rfl)

end Rules

end OAI.NumberTheory.HeckeWeil.T
