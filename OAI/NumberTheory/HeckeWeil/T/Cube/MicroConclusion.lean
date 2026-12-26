/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Pins

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid.Challenge

open Tensor TensorPrice Finset CAT
open Geodesic (Geometry)
open scoped Classical BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K ι : Type} [Field K] [Fintype ι]

/-- Error after multiplying a fine stencil by N. The terms in A² come
from motion to the marks, the boundary correction and finite Jensen. -/
def fee (ι : Type) [Fintype ι] (A h : ℝ) :=
  h * (1 + Fintype.card ι * (1 + 21 * A ^ 2))

structure Ready (c : Challenge (E := E) K ι) (A : ℝ) (r : Batch) : Prop where
  large : 1 ≤ A
  low : extent c.v ≤ A
  pay : c.price c.T ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W}
    : W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  wire : 16 * r.h * A ≤ 1
  small : fee ι A r.h ≤ c.η
  bill : (Fintype.card ι : ℝ) ^ 2 * (fee ι A r.h + 280 * r.h * A) * (A / c.η) ≤ 1 / 8
  core : c.price c.T - 1 ≤ (1 - 2 * r.h) ^ Fintype.card ι * (c.price c.T - 1 / 2)

variable [Laws] [Geometry K] {c : Challenge (E := E) K ι} {A : ℝ} {r b : Batch}
variable {X : Type} [MetricSpace X] [Space X] {p : Price K X}
  {a : Boundary ι r → X}

/-- At either scale the step has relative size t and the averaging
box has side r.n times the step. The labels may drift by t*r.h*A. -/
lemma Ready.smooth (ok : Ready c A r) (e : p.d = dist) (near : c.Near (p.pull a))
    {m l R : ℕ} (hl : 0 < l) (ratio : R = r.n * l) (wide : m + 2 * R ≤ N r b * 2)
    {t : ℝ} (ht : t = l / (N r b : ℝ)) (fine : r.h ^ 6 ≤ t * r.h)
    (f : Mesh ι X) (close : ∀ x ∈ box ι (m + 2 * R),
      dist (f x) (a (mark r b x)) ≤ t * r.h * A) :
    ∃ g : Mesh ι X,
      (∀ x, Mean (grid ι R) (r.h / N r b) (fun y => f (x + y)) (g x)) ∧
      (∀ x ∈ box ι m, dist (g x) (a (mark r b x)) ≤ 16 * r.n * t * A) ∧
      ∀ x ∈ grid ι m, ∀ W ∈ c.L, N r b * p.pull (stencil g x) W ≤ c.price W + fee ι A r.h := by
  have hn : (0 : ℝ) < N r b := by exact_mod_cast N_pos ..
  have hr := r.hpos
  have ha := zero_lt_one.trans_le ok.large
  have ht0 : 0 < t := ht.symm ▸ (by positivity : 0 < l / (N r b : ℝ))
  have hlR : l ≤ R := ratio ▸ Nat.le_mul_of_pos_left l r.pos
  have hR := hl.trans_le hlR
  have h₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h₂ : (1 : ℝ) ≤ r.n := by exact_mod_cast r.pos
  have δ : r.h / N r b ≤ t * r.h := by rw [ht, div_mul_eq_mul_div]; gcongr; nlinarith
  let δ₀ := t * r.h * A
  have b₁ : r.h ^ 6 ≤ δ₀ := fine.trans (le_mul_of_one_le_right (by positivity) ok.large)
  have b₂ : δ₀ ≤ t * A := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right ht0.le r.h_le) ha.le
  let P := FlatGrid.pos c.v (N r b)
  let a' := a ∘ mark r b
  let z := refPos r c.v ∘ mark r b
  have ref x (hx : x ∈ box ι (m + 2 * R)) : dist (z x) (P x) ≤ δ₀ :=
    (mark_err (c := c) (mem_box.mpr fun i => (mem_box.mp hx i).trans wide)).trans
      (mul_le_mul fine ok.low (extent_nonneg _) (by positivity))
  have pair x y : dist (a' x) (a' y) ≤ dist (z x) (z y) + δ₀ := by
    have d := (abs_le.mp (near.pairs (mark r b x) (mark r b y))).2
    rw [Price.d_pull, e] at d
    exact sub_le_iff_le_add'.mp (d.trans b₁)
  have within x (hx : x ∈ box ι (m + 2 * R)) y (hy : y ∈ box ι (m + 2 * R)) :
      dist (a' x) (f y) ≤ dist (P x) (P y) + 4 * δ₀ := by
    have g := dist_triangle4 (z x) (P x) (P y) (z y)
    rw [dist_comm (P y)] at g
    have d : dist (a' y) (f y) ≤ δ₀ := by rw [dist_comm]; exact close y hy
    linarith only [g, dist_triangle (a' x) (a' y) (f y), d, pair x y, ref x hx, ref y hy]
  have : Nonempty X := ⟨f 0⟩
  choose g hg using fun x => mean_exists (grid ι R) (div_pos hr hn) (fun y => f (x + y))
  have inside x (hx : x ∈ box ι (m + R)) : x ∈ box ι (m + 2 * R) :=
    mem_box.mpr fun i => (mem_box.mp hx i).trans (by omega)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    have ge : t * A ≤ (r.n : ℝ) * t * A := by gcongr; exact le_mul_of_one_le_left ht0.le h₂
    have d : r.h / N r b ≤ δ₀ := δ.trans (le_mul_of_one_le_right (by positivity) ok.large)
    apply le_trans (mean_close (grid_nonempty hR) (hg x) (by positivity)
      (x := a' x) (C := r.n * t * A + 4 * δ₀) ?_)
    · linarith only [d, b₂, ge, mul_nonneg ht0.le ha.le]
    intro y hy
    have hy' := grid_box hy
    refine (within x (mem_box.mpr fun i => (mem_box.mp hx i).trans (by omega))
      _ (inside _ (box_add hx hy'))).trans (add_le_add_left ?_ _)
    apply (dist_pos_add c.v x hy' (N r b)).trans
    rw [ht, ratio, Nat.cast_mul, mul_div_assoc]
    gcongr; exact ok.low
  intro x hx W hW
  let F (u : ι → X) := p.pull u W
  have mot u v : F u ≤ F v + (∑ i, dist (u i) (v i)) * A := by
    simpa only [e] using ok.motion p u v hW
  have hm i : Mean (grid ι R) (r.h / N r b)
      (fun y => shifts (fun w => f (x + w)) y 1 i) (stencil g x i) := by
    simpa only [stencil, shifts, add_left_comm, add_comm, add_assoc] using hg (x + step i 1)
  have pad y (hy : y ∈ box ι (m + R)) i n (hn : n ≤ l) :
      y + step i n ∈ box ι (m + 2 * R) := by
    rw [two_mul, ← add_assoc]
    exact box_add hy (mem_box.mpr fun j => (step_le i n j).trans (hn.trans hlR))
  have stepBound i y (hy : y ∈ grid ι R) n (h : n ≤ l) :
      dist (f (x + y)) (f (x + (y + step i n))) ≤ 6 * t * A := by
    rw [← add_assoc]
    have hxy := box_add (grid_box hx) (grid_box hy)
    have d := within _ (inside _ hxy) _ (pad _ hxy i n h)
    have u : dist (P (x + y)) (P (x + y + step i n)) ≤ t * A := by
      rw [ht]
      refine (dist_pos_add c.v _ (mem_box.mpr (step_le i n)) _).trans ?_
      exact mul_le_mul (by gcongr) ok.low (extent_nonneg _) (by positivity)
    have v : dist (f (x + y)) (a' (x + y)) ≤ δ₀ := close _ (inside _ hxy)
    linarith only [u, v, d, b₂, dist_triangle (f (x + y)) (a' (x + y)) (f (x + y + step i n))]
  -- At a coarse step compare prices first to the actual marks, then to
  -- the flat marks and finally to an exact translated copy of the stencil.
  have cost y (hy : y ∈ grid ι R) :
      F (shifts (fun w => f (x + w)) y l) ≤ t * c.price W + t * r.h +
        2 * Fintype.card ι * δ₀ * A := by
    let u i := mark r b (x + y + step i l)
    have hxy := box_add (grid_box hx) (grid_box hy)
    have hstep i := pad _ hxy i l le_rfl
    have low := ok.motion c.H (refPos r c.v ∘ u) (fun i => P (x + y) + t • c.v i) hW
    have high := mot (shifts (fun w => f (x + w)) y l) (a ∘ u)
    have mid := near.test W hW u
    rw [Challenge.ref, ← Price.pull_comp, ← Price.pull_comp] at mid
    rw [c.base.dist] at low
    have x₁ := sum_le_sum (s := univ) (fun i _ => close _ (hstep i))
    have x₂ := sum_le_sum (s := univ) (fun i _ => ref _ (hstep i))
    simp only [u, shifts, Function.comp_apply, F, ← add_assoc] at high mid
    simp only [z, P, Function.comp_apply, pos_add, pos_step, ← ht] at x₂
    simp only [u, P, Function.comp_apply, pos_add] at low
    simp only [sum_const, nsmul_eq_mul, card_univ] at x₁ x₂
    unfold F
    have sh := shifted (c := c) ht0.le (P (x + y)) W
    simp only [P, pos_add] at sh
    linear_combination high + mid + low + sh + A * x₁ + A * x₂ + fine
  have up := carry_jensen hl hlR (by positivity : 0 ≤ 6 * t * A) (div_pos hr hn)
    (fun w => f (x + w)) hm stepBound F (fun _ => Price.nonneg ..)
    (fun _ => Laws.colocate ..) ha.le mot (fun u v t => Geodesic.chord p e u v t W) cost
  refine (mul_le_mul_of_nonneg_left up hn.le).trans ?_
  unfold δ₀ fee
  rw [ht, ratio, Nat.cast_mul, Batch.h]
  have := r.pos_real
  field_simp
  exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid.Challenge
