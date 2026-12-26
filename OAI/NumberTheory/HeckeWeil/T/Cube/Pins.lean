/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Cube.Micro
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
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 6
  test (W) : W ∈ c.L → ∀ u : ι → Boundary ι r, p.pull u W ≤ (c.ref r).pull u W + r.h ^ 6

lemma nhds (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 6 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact ((Price.continuous_d i j).tendsto _).eventually
      (Metric.closedBall_mem_nhds _ (pow_pos r.hpos _))
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, ∀ u : ι → Boundary ι r,
      p.pull u W ≤ (c.ref r).pull u W + r.h ^ 6 := by
    refine (eventually_all_finset _).mpr fun W _ => eventually_all.mpr fun u => ?_
    exact ((Price.continuous_eval (Obj.map u W)).tendsto _).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ (pow_pos r.hpos _)))
  filter_upwards [hp, h] with p hp' h' using ⟨hp', h'⟩

abbrev outline [Nontrivial E] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  C := r.n ^ 3

variable {c}

lemma mark_err {x} (hx : x ∈ box ι (N r b * 2)) :
    dist (refPos r c.v (mark r b x)) (FlatGrid.pos c.v (N r b) x) ≤ r.h ^ 6 * extent c.v := by
  rw [mark, ref_anchor]
  · simpa only [Batch.side, Batch.h, Nat.cast_pow, inv_pow, N] using
      cell_dist b.pos c.v r.side x
  · rw [N, mul_right_comm] at hx
    exact cell_box b.pos hx

omit [Fintype ι] in
/-- Translate a homogeneous price using joint convexity. -/
lemma shifted [Laws] [Geometry K] {t : ℝ} (ht : 0 ≤ t) (x : E) (W) :
    c.H.pull (fun i => x + t • c.v i) W ≤ t * c.price W := by
  have h := Geodesic.joint c.H (fun _ => (2 : ℝ) • x) (fun i => (2 * t) • c.v i)
    (fun i => x + t • c.v i) (t := 1 / 2) (by constructor <;> norm_num) (fun i => by
      rw [c.base.dist, mul_smul]
      have e : (2 : ℝ) • x - (2 : ℝ) • (t • c.v i) = (2 : ℝ) • (x - t • c.v i) :=
        (smul_sub ..).symm
      constructor <;> rw [dist_eq_norm, dist_eq_norm, e, norm_smul, two_smul] <;>
        simp only [show x + x - (x + t • c.v i) = x - t • c.v i by abel,
          show x + t • c.v i - (t • c.v i + t • c.v i) = x - t • c.v i by abel] <;>
        norm_num <;> ring) W
  rw [show c.H.pull (fun _ => (2 : ℝ) • x) W = 0 from Laws.colocate ..,
    c.base.homog.place (by positivity)] at h
  unfold price
  linarith

end Challenge
end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
