/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Families
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Signs
public import OAI.NumberTheory.RankCircuits.Rich.Optimization
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

variable {G : Scale} {I : Obj} {f : I → G.R}

theorem Reward.bdd_above (hf : Reward f) : ∃ b, ∀ i, f i ≤ b := by
  cases isEmpty_or_nonempty I
  · exact ⟨0,isEmptyElim⟩
  obtain ⟨i,h⟩ := hf.exists_max
  exact ⟨_,h⟩

/-- Compose with a function admitting nonnegative subgradients on
a bounding interval; require legality of values and slopes along
the probe mesh. -/
theorem Reward.of_tangent (hf : Reward f)
    (g s : G.R → G.R)
    (a b : G.R) (ab : a ≤ b) (bound : ∀ i, f i ∈ Set.Icc a b)
    (nn : ∀ x ∈ Set.Icc a b, 0 ≤ s x)
    (tan : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, g x + s x * (y - x) ≤ g y)
    (lg : Legal (fun j => g (Scale.probeMesh a b j)) := by rich)
    (ls : Legal (fun j => s (Scale.probeMesh a b j)) := by rich) :
    Reward (fun i => g (f i)) := by
  let t := Scale.probeMesh a b
  have ht j : t j ∈ Set.Icc a b := Scale.probeMesh_bounds ab j
  have tg : Global t := by rich
  have gg : Global (fun j => g (t j)) := lg.global
  have sg : Global (fun j => s (t j)) := ls.global
  have sn j := nn (t j) (ht j)
  refine Reward.is_max (f := fun i j => g (t j) + s (t j) * (f i - t j))
    (fun i j => tan _ (ht j) _ (bound i)) ?_ (by rich)
  intro i
  obtain ⟨j,hj⟩ := Scale.probeMesh_surject (bound i).1 (bound i).2
  exact ⟨j,by simp [t,hj]⟩

/-- Square the absolute value using the supporting lines of the square on
the nonnegative half-line. -/
@[rich 980] theorem TwoWay.reward_sq (hf : TwoWay f) : Reward (fun i => f i ^ 2) := by
  obtain ⟨b,h⟩ := hf.reward_abs.bdd_above
  refine (hf.reward_abs.of_tangent (fun x => x ^ 2) (fun x => 2 * x)
    0 (max b 0) (le_max_right ..) (fun i => ⟨abs_nonneg _,le_max_of_le_left (h i)⟩)
    (fun _ hx => mul_nonneg (by norm_num) hx.1)
    (fun x _ y _ => by linarith [sq_nonneg (x-y)])).congr (fun i => sq_abs _)
