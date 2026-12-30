/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.QPrice.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push

/-!
# Relabeling sparse presentations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)

open OAI.NumberTheory.ExtendedRiemannHypothesis.View (push)

variable {X Y I : Type} {L : Layout S X} {M : Layout S Y}

/-- On records satisfying `P`, the label `g` can be read at site `a` if it is
constant on each fiber of the coordinate there. -/
lemma read_at [Nonempty Y] (a : S) (P : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ i j, P i → P j → L.rel a (f i) (f j) → g i = g j) :
    ∃ k : X → Y, L.At a k ∧ ∀ i, P i → k (f i) = g i := by
  have factor : Function.FactorsThrough (fun i : Subtype P => g i)
      (fun i => L.coord a (f i)) :=
    fun i j e => h i j i.property j.property ((L.coord_eq_iff ..).mp e)
  obtain ⟨u, hu⟩ := (Function.factorsThrough_iff _).mp factor
  exact ⟨_, (L.at_coord a).then_apply u, fun i hi => (congrFun hu ⟨i, hi⟩).symm⟩

lemma local_extend [Nonempty Y] (P : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ s i j, P i → P j → L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    ∃ k : X → Y, L.Local M k ∧ ∀ i, P i → k (f i) = g i := by
  -- Read the output coordinates separately, then assemble them using the layout.
  choose k hk eq using fun a => read_at (L := L) a P f (fun i => M.coord a (g i))
    (fun i j hi hj r => (M.coord_eq_iff ..).mpr (h a i j hi hj r))
  have localCoords : L.Local (Layout.pi fun a => Layout.atom a (M.Leg a))
      (fun x a => k a x) :=
    Layout.local_pi fun a => (hk a).local_atom
  refine ⟨_, M.local_legEquiv.symm.comp localCoords, ?_⟩
  intro i hi
  exact M.legEquiv.symm_apply_eq.mpr (funext fun a => eq a i hi)

lemma push_shared {I J : Type} [Nonempty J] (K : Type) [Field K] :
    push (fun i (_ : J) => i) (fun _ => 1) = shared J I K := by
  classical
  let j := Classical.arbitrary J
  funext x
  unfold shared
  split
  · rename_i h
    have e : x = fun _ => x j := funext fun _ => h _ _
    rw [e]
    exact View.push_injective (Function.const J) Function.const_injective (fun _ => 1) (x j)
  · rename_i h
    apply View.push_of_notMem
    rintro ⟨i,rfl⟩
    exact h (fun _ _ => rfl)

variable [Finite X] [Finite Y] [Finite I]

lemma val_push_le {f : X → Y} (hf : L.Local M f) (T : X → K) :
    p.val M (push f T) ≤ p.val L T := by
  classical
  let := Fintype.ofFinite X
  exact p.val_le_of_push hf (View.push_apply _ _)

/-- A comparison principle for sparse presentations. If, on nonzero-weight
records, site information in the first labeling determines that in the second,
the price can only decrease in passing to the second. -/
lemma val_push_le_push (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    p.val M (push g t) ≤ p.val L (push f t) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [show push g t = 0 from funext fun y => isEmptyElim y, p.val_zero]
    exact bot_le
  obtain ⟨k,hk,e⟩ := local_extend _ f g h
  have eq : push g t = push k (push f t) := by
    let := Fintype.ofFinite I
    rw [View.push_push]
    funext y
    rw [View.push_apply, View.push_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i = 0
    · simp [h]
    · rw [Function.comp_apply, e i h]
  rw [eq]
  exact p.val_push_le hk _

end OAI.NumberTheory.RankCircuits.QPrice
