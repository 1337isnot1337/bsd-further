/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lipschitz extensions along dense parametrizations

The index type needs no topology. The bound in the ambient space makes the
assignment constant on each fibre, even when the parametrization repeats points.
-/

namespace OAI.NumberTheory

/-- Extend a Lipschitz assignment uniquely with the same constant. -/
public theorem denseLipschitz {ι X Y : Type*}
    [PseudoEMetricSpace X] [EMetricSpace Y] [CompleteSpace Y]
    {j : ι → X} (hj : DenseRange j) (f : ι → Y) (K : NNReal)
    (h : ∀ a b, edist (f a) (f b) ≤ K * edist (j a) (j b)) :
    ∃! g : C(X, Y), LipschitzWith K g ∧ ∀ a, g (j a) = f a := by
  choose s hs using fun x : Set.range j => x.property
  have lip : LipschitzWith K (f ∘ s) := by
    intro x y
    simpa only [hs, Function.comp_apply, Subtype.edist_eq] using h (s x) (s y)
  have bound := Dense.lipschitzWith_extend hj lip
  let g : C(X, Y) := ⟨_, bound.continuous⟩
  have agree (a) : g (j a) = f a := by
    let x : Set.range j := ⟨j a, a, rfl⟩
    refine (Dense.extend_eq hj lip.continuous x).trans ?_
    apply edist_le_zero.mp
    refine (h (s x) a).trans_eq ?_
    rw [hs, show x.val = j a from rfl, edist_self, mul_zero]
  refine ⟨g, ⟨bound, agree⟩, ?_⟩
  intro u hu
  exact DFunLike.coe_injective (hj.equalizer u.continuous g.continuous
    (funext fun a => (hu.2 a).trans (agree a).symm))

/-- The same extension principle with the bound expressed in real distances. -/
public theorem denseLipschitzDist {ι X Y : Type*}
    [PseudoMetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {j : ι → X} (hj : DenseRange j) (f : ι → Y) (K : NNReal)
    (h : ∀ a b, dist (f a) (f b) ≤ K * dist (j a) (j b)) :
    ∃! g : C(X, Y), LipschitzWith K g ∧ ∀ a, g (j a) = f a := by
  let _ := PseudoMetricSpace.induced j inferInstance
  have lip : LipschitzWith K f := LipschitzWith.of_dist_le_mul h
  exact denseLipschitz hj f K lip

/-- A separately distance-preserving tensor extends in both variables.
The maximum product distance bounds each of the two legs of the triangle.
Real addition attains the factor two between (0, 0) and (1, 1). -/
public theorem denseTensor {ι κ X Y Z : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MetricSpace Z] [CompleteSpace Z]
    {j : ι → X} {k : κ → Y} (hj : DenseRange j) (hk : DenseRange k) (t : ι → κ → Z)
    (hl : ∀ a b c, dist (t a c) (t b c) = dist (j a) (j b))
    (hr : ∀ a b c, dist (t a b) (t a c) = dist (k b) (k c)) :
    ∃! g : C(X × Y, Z), LipschitzWith 2 g ∧ (∀ a b, g (j a, k b) = t a b) ∧
      (∀ x x' y, dist (g (x, y)) (g (x', y)) = dist x x') ∧
      (∀ x y y', dist (g (x, y)) (g (x, y')) = dist y y') := by
  have extension := denseLipschitzDist (hj.prodMap hk) (Function.uncurry t) 2 (by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [Function.uncurry_apply_pair, Prod.map_apply, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
    refine (dist_triangle _ (t c b) _).trans ?_
    rw [hl, hr]
    exact add_le_add (le_max_left ..) (le_max_right ..))
  obtain ⟨g, ⟨lip, agree⟩, unique⟩ := extension
  have map (a b) : g (j a, k b) = t a b := agree (a, b)
  refine ⟨g, ⟨lip, map, ?_, ?_⟩, ?_⟩
  · rw [← Prod.forall', ← Prod.forall']
    refine isClosed_property ((hj.prodMap hj).prodMap hk) ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro ⟨⟨a, b⟩, c⟩
      simp only [Prod.map_apply, map, hl]
  · rw [← Prod.forall', ← Prod.forall']
    refine isClosed_property ((hj.prodMap hk).prodMap hk) ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rintro ⟨⟨a, b⟩, c⟩
      simp only [Prod.map_apply, map, hr]
  · intro u hu
    exact unique u ⟨hu.1, fun p => hu.2.1 p.1 p.2⟩

end OAI.NumberTheory
