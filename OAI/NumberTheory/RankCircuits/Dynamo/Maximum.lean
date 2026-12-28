/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

/-!
Maximum principle for absorbing networks. No induction over external
claims: test where a legal scalar observable attains its maximum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

variable {I : Obj} {g : Scale}

/-- Scalar maximum principle with drift. Here inputs and budget are legal,
but the averaging steps themselves may be completely external. -/
theorem absorb [Testable I]
    (f b : I → g.R) (lf : Legal f) (lb : Legal b)
    (ε : g.R) (step : ∀ i,
      0 ≤ b i ∧
      (f i ≤ b i * ε ∨ ∃ (w : Weights) (u : Pin → I),
        w.E (fun p => b (u p)) + 1 ≤ b i ∧
        f i ≤ w.E (fun p => f (u p)) + ε)) (e : 0 ≤ ε) (i : I) :
    f i ≤ b i * ε := by
  by_contra! bad
  -- Keep the excess positive at i. Each averaging step now costs at least δ in excess.
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (sub_pos.mpr bad) (b i)
  have : Nonempty I := ⟨i⟩
  obtain ⟨j, hmax⟩ := Legal.exists_max (f := fun a => f a - b a * (ε + δ)) (by legal)
  have above : 0 < f j - b j * (ε + δ) := by
    apply lt_of_lt_of_le _ (hmax i)
    cash only [small]
  rcases step j with ⟨nonneg, base | ⟨w, u, drift, s⟩⟩
  · cash only [above, nonneg, base, pos]
  have avg_le : w.E (fun p => f (u p)) - w.E (fun p => b (u p)) * (ε + δ) ≤
      f j - b j * (ε + δ) := by
    focus_sum
    exact fun p => hmax (u p)
  cash only [avg_le, drift, s, e, pos]

end OAI.NumberTheory.RankCircuits.Dynamo
