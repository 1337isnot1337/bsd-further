/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Cube.MicroConclusion
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] {r b : Batch}

namespace Challenge

variable (c : Challenge (E := E) K ι)

/-- Challenge reference price. -/
def price : Price K ι := c.H.pull c.v

/-- Boundary reference price. -/
def ref (r) := c.H.pull (refPos r c.v)

/-- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n : ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually
      (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, h] with p hp' h' using ⟨hp', h'⟩

/-- One wire repeated about once per unit of inverse bin diameter. -/
def penalty (r : Batch) := ⌊(r.side : ℝ) / (extent c.v + 1)⌋₊

/-- Outline from this challenge and coarse mesh. -/
abbrev outline [Nontrivial E] [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  C := c.penalty r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ := 2 * (extent c.v + 1) * c.price c.T

omit [InnerProductSpace ℝ E] in
lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

open CAT in
lemma near_mark {X : Type} [MetricSpace X] [Space X]
    {A : Boundary ι r → X} {g : Mesh ι X} (h : Net c.v A)
    (smooth : Smooth b.n (A ∘ mark r b) g) (x : Hidden ι r b) :
    c.penalty r * dist (g x.val) (A (mark r b x.val)) ≤ 1 := by
  have he := extent_nonneg c.v
  suffices dist (g x.val) (A (mark r b x.val)) ≤ r.h^2 * (extent c.v + 1) by
    refine le_trans (mul_le_mul (Nat.floor_le (by positivity)) this dist_nonneg
      (by positivity)) ?_
    rw [← r.inv_side]
    have := r.side_pos
    exact le_of_eq (by field_simp)
  apply smooth (fun g => dist (g x.val) _ ≤ _)
  · intro y hy
    obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val hy
    dsimp only [Function.comp_apply]
    rw [dist_comm]
    refine (h.bound ..).trans ?_
    have hx : cell b.n x.val ∈ box ι r.side := cell_box b.pos x.property
    rw [mark, mark, eq, ref_anchor _ (box_add hx hz),
      ref_anchor _ (mem_box.mpr fun i => Nat.le_succ_of_le (mem_box.mp hx i)), mul_add, mul_one]
    refine add_le_add ?_ (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    simpa only [Nat.cast_one, one_div, r.inv_side] using dist_pos_add c.v (cell b.n x.val) hz r.side
  · exact fun _ _ hu hv => Geoconvex.closedBall _ _ hu hv halfTime

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
