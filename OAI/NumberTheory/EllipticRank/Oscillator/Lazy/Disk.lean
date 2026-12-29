/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Cash.Field
public import OAI.NumberTheory.RankCircuits.NSA.RTrop

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth

/-- Part of an arena (e.g. those points within a finite distance
of a given point) with distances seen at possibly coarser resolution.
No separation required. -/
structure Disk (g : Scale) where
  Pt : Type 1
  d : Pt → Pt → g.R
  nn (x y) : 0 ≤ d x y
  comm (x y) : d x y = d y x
  self (x) : d x x = 0
  quad (x y X Y) : d x Y ^ 2 + d y X ^ 2 ≤
    d x X ^ 2 + d y Y ^ 2 + 2 * d x y * d X Y
  mid : Pt → Pt → Pt
  midpoint (x y w) : d (mid x y) w ^ 2 ≤
    (d x w ^ 2 + d y w ^ 2)/2 - d x y ^ 2/4

attribute [cash_rule rhs] Disk.nn
attribute [cash_rule] Disk.self

namespace Disk
variable {g : Scale} (V : Disk g)

theorem triangle (x y z) : V.d x z ≤ V.d x y + V.d y z := by
  cash [V.quad x y y z]

structure Seg (t : g.R) (x y z : V.Pt) : Prop where
  left : 0 ≤ t
  right : t ≤ 1
  cn (w) : V.d z w ^ 2 ≤
    (1-t) * V.d x w ^ 2 + t * V.d y w ^ 2 - t * (1-t) * V.d x y ^ 2

theorem seg_mid (x y) : V.Seg (1/2) x y (V.mid x y) :=
  ⟨by cash, by cash, fun w => by cash [V.midpoint x y w]⟩

namespace Seg
variable {V} {x y z X Y Z : V.Pt} {t : g.R}
variable (p : V.Seg t x y z) (q : V.Seg t X Y Z)

include p
theorem cn_left (w) : V.d w z ^ 2 ≤
    (1 - t) * V.d w x ^ 2 + t * V.d w y ^ 2 - t * (1 - t) * V.d x y ^ 2 := by
  rw [V.comm w z, V.comm w x, V.comm w y]
  exact p.cn w

/-- The two bounds from convexity exhaust the length of the segment. -/
theorem lengths : V.d x z = t * V.d x y ∧ V.d z y = (1 - t) * V.d x y := by
  have left : V.d x z ≤ t * V.d x y := by
    cash [p.cn_left x, p.left]
  have right : V.d z y ≤ (1 - t) * V.d x y := by
    cash [p.cn y, p.right]
  have total := V.triangle x z y
  constructor
  · cash
  · cash

theorem starts : V.d x z = t * V.d x y := p.lengths.1

include q
theorem dist : V.d z Z ≤ (1-t) * V.d x X + t * V.d y Y := by
  have cross := V.quad x X y Y
  rw [V.comm X y] at cross
  have ht := p.left
  have hs := sub_nonneg.mpr p.right
  apply le_of_sq_le_sq _ (by cash)
  -- The quadrilateral bound controls the mixed term in the square.
  linear_combination p.cn Z + (1 - t) * q.cn_left x + t * q.cn_left y + t * (1 - t) * cross
end Seg

theorem mid_dist (x y X Y) :
    V.d (V.mid x y) (V.mid X Y) ≤ (V.d x X + V.d y Y)/2 := by
  cash [(V.seg_mid x y).dist (V.seg_mid X Y)]

def loss (x y z) :=
  (V.d x y ^ 2 + V.d y z ^ 2)/2 - V.d x z ^ 2/4

theorem loss_ge (x y z) : V.d y (V.mid x z) ^ 2 ≤ V.loss x y z := by
  rw [loss, V.comm y (V.mid x z), V.comm y z]
  exact V.midpoint x z y

@[cash_rule rhs] theorem loss_nn (x y z) : 0 ≤ V.loss x y z :=
  (sq_nonneg _).trans (V.loss_ge x y z)

/-- Re-centering defect at midpoint. -/
theorem loss_mid (x z) : V.loss x (V.mid x z) z = 0 := by
  obtain ⟨left, right⟩ := (V.seg_mid x z).lengths
  rw [loss, left, right]
  ring

theorem loss_move (x y z X Z) {r : g.R} (dr : V.d x X + V.d z Z ≤ 2*r) :
    V.loss X y Z ≤ V.loss x y z + 2*r*V.d y (V.mid x z) + r^2 := by
  have a := V.loss_ge x (V.mid X Z) z
  rw [V.comm (V.mid X Z) (V.mid x z)] at a
  have b := V.loss_mid X Z
  have k : V.loss X y Z ≤ V.loss x y z +
      (V.d x X + V.d z Z) * V.d y (V.mid X Z) -
        V.d (V.mid x z) (V.mid X Z) ^ 2 := by
    -- Pair each endpoint with its replacement, keeping the same two centers.
    unfold loss at a b ⊢
    linear_combination
      (V.quad x X y (V.mid X Z) + V.quad y (V.mid X Z) z Z) / 2 + a + b
  cash only [k,dr,V.triangle y (V.mid x z) (V.mid X Z),V.d (V.mid x z) (V.mid X Z) - r]

end Disk
end OAI.NumberTheory.RankCircuits.Ramp
