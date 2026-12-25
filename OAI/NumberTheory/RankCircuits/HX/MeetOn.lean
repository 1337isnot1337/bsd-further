/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Meet
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

/-!
# Intersections of cuts over an internal set of indices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sub
open NSA IPred
open scoped Classical

variable {G : Scale} {κ : Sig G} {C : HX G κ} {X : C.Obj}
variable {I : NSA.Obj.{0}} [G.Small I]

/-- Intersection of the cuts with index in `P`. -/
def meetOn (U : I → X.Sub) (P : IPred I) : X.Sub := ⋀ₕ i, (if i ∈ P then U i else ⊤)

-- Inferring the Law of the full dependent function needs to unfold its argument types.
set_option backward.isDefEq.respectTransparency false in
@[legal] theorem legal_meetOn : Legal (@meetOn G κ C) := by unfold meetOn; legal

@[simp] theorem meetOn_empty (U : I → X.Sub) : meetOn U emptyP = ⊤ := by simp [meetOn]
@[simp] theorem meetOn_full (U : I → X.Sub) : meetOn U fullP = meet U := by simp [meetOn]

theorem meetOn_le {U : I → X.Sub} {P : IPred I} {i : I} (h : i ∈ P) : meetOn U P ≤ U i :=
  (meet_le _ i).trans (by simp [h])

theorem le_meetOn {U : I → X.Sub} {P : IPred I} {D : X.Sub} (h : ∀ i ∈ P, D ≤ U i)
    (l : Legal U := by legal) : D ≤ meetOn U P :=
  le_meet fun i => by split; exact h i ‹_›; exact le_top

theorem meetOn_plus (U : I → X.Sub) (i : I) (P : IPred I) (l : Legal U := by legal) :
    meetOn U (plus i P) = meetOn U P ⊓ U i :=
  le_antisymm
    (le_inf (le_meetOn fun _ hj => meetOn_le (by simp [hj])) (meetOn_le (by simp)))
    (le_meetOn fun j hj => by
      rcases mem_plus.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (meetOn_le hj))

theorem meetOn_mem {U : I → X.Sub} {P : IPred I} {x : X.El ⊤} (h : ∀ i ∈ P, x ∈ₕ U i)
    (l : Legal U := by legal) : x ∈ₕ meetOn U P := by
  rw [meetOn, mem_meet]
  intro i
  split
  · exact h i ‹_›
  · simp

end OAI.NumberTheory.RankCircuits.HX.Obj.Sub
