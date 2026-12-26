/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Signal
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum
public import OAI.NumberTheory.HeckeWeil.T.Basic.Gen

/-!
# Pairs of routes

A sparse wiring with tagged choice of route. The view on a route
tells which part of the row data goes to each site. The two
branch prices give an upper bound via the sum inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {A : Type}

/--
Structure of routes. Each sends one column per row index.
A tag is present at some site.
-/
structure Routes (g : Gen ℚ A) where
  x : Bool → A → g.X
  col : ∀ i a b, g.T a (x i b) = if a = b then 1 else 0
  cover : ∀ a k, g.T a k ≠ 0 → ∃ i b, x i b = k
  tag : ∃ p, ∀ i a j b, g.view.rel p (x i a) (x j b) → i = j

namespace Routes
variable {g : Gen ℚ A}

def view (r : Routes g) (i : Bool) : View Plane A := g.view.comap (r.x i)

lemma full [Finite A] (r : Routes g) : g.Full := by
  let := Fintype.ofFinite A
  refine Fintype.linearIndependent_iff.mpr fun w hw a => ?_
  simpa [r.col] using congrFun hw (r.x false a)

def slice (r : Routes g) (i : Bool) : Matrix A g.X ℚ :=
  Matrix.of fun a k => if k = r.x i a then 1 else 0

lemma slice_col (r : Routes g) (i : Bool) (a b : A) :
    r.slice i a (r.x i b) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [slice, h]
  have he : r.x i b ≠ r.x i a := by
    intro e
    have := r.col i a b
    simp [e, r.col, h] at this
  simp [slice, he, h]

lemma slices (r : Routes g) (a : A) (k : g.X) : g.T a k = ∑ i, r.slice i a k := by
  by_cases he : ∃ i b, r.x i b = k
  · obtain ⟨i,b,rfl⟩ := he
    rw [Finset.sum_eq_single i, slice_col, r.col]
    · intro j _ hj
      have : r.x i b ≠ r.x j a := by
        intro e
        obtain ⟨p,hp⟩ := r.tag
        exact hj (hp j a i b (e ▸ g.view.refl ..))
      simp [slice, this]
    · simp
  · rw [not_ne_iff.mp (mt (r.cover a k) he)]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => he ⟨i,a,e.symm⟩)).symm

def move (r : Routes g) (m : Plane → Plane) : Routes (g.move m) where
  x := r.x
  col := r.col
  cover := r.cover
  tag := by
    obtain ⟨p, hp⟩ := r.tag
    exact ⟨m p, fun _ _ _ _ h => hp _ _ _ _ (h p rfl)⟩

lemma view_move (r : Routes g) (m : Plane → Plane) (i : Bool) :
    (r.move m).view i = (r.view i).map m := rfl

end Routes
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
