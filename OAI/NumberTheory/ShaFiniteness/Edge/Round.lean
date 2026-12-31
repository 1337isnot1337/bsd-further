/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Tiny
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Base
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Rounding

/-!
# Rounding for thermal packing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real Filter Topology
open OAI.NumberTheory.BSD.RADCOM.C14

universe u
variable (p : Param)

def δ : ℝ := 1 / p.P ^ 3000

lemma δ_pos : 0 < δ p := one_div_pos.mpr (pow_pos p.P_pos _)

lemma hasGrid :
    ∃ g : Levels, g.lo = -(2*p.P) ∧ g.hi = 2*p.P ∧ g.mesh ≤ δ p / 2 :=
  Levels.exists_fine (by linarith [p.P_pos]) (half_pos (δ_pos p))

def grid := (hasGrid p).choose

variable {X : Type u} [Flags X]

/-- Round on a fine mesh after clipping, then center. -/
def mesh (x : X) : X :=
  shift ((grid p).round x) (-len ((grid p).round x))

-- This is Rounding.rnd on the grid chosen for p.
lemma mesh_len (hn : rate X = 1) (x : X) : len (mesh p x) = 0 :=
  Rounding.rnd_len hn (grid p) x

lemma mesh_simple (x : X) : Simple (mesh p x) :=
  Rounding.rnd_simple (grid p) x

lemma mesh_cut (x : X) (P : Obj X → Prop) (ht : P ⊤) (hb : P ⊥)
    (hx : ∀ t, P (cut x t)) (t) : P (cut (mesh p x) t) := by
  rw [mesh, cut_shift]
  exact ((grid p).supports_round x).cases_cut ht hb (fun i => by rw [Levels.cut_round]; apply hx) _

lemma grid_spec :
    (grid p).lo = -(2*p.P) ∧ (grid p).hi = 2*p.P ∧ (grid p).mesh ≤ δ p / 2 :=
  (hasGrid p).choose_spec

lemma mesh_cap (hn : rate X = 1) (x : X) : InCap (-(p.P^2)) (p.P^2) (mesh p x) := by
  apply Rounding.rnd_cap hn (grid p) x
  rw [(grid_spec p).1, (grid_spec p).2.1]
  calc
    2 * p.P - -(2 * p.P) = 4 * p.P ^ 1 := by ring
    _ ≤ p.P ^ 2 := p.mul_P_pow_le (by norm_num) (by norm_num)

variable {p} {x : X}

structure Regular (p : Param) (x : X) : Prop where
  norm : rate X = 1
  center : len x = 0
  upper : Bnd 0 x 1 p.P
  lower : Bnd x 0 1 p.P

lemma Regular.clip_dist (h : Regular p x) :
    dist x (clip x (-(2*p.P)) (2*p.P)) ≤ δ p / 2 := by
  apply le_of_sq_le_sq _ (half_pos (δ_pos p)).le
  rw [dist_sq_clip]
  have plus : Bill (displ 0 x) (fun t => exp t) (exp p.P) := by
    simpa [Moment] using h.upper.moment
  have minus : Bill (displ 0 x) (fun t => exp (-t)) (exp p.P) := by
    simpa [Moment] using h.lower.reverse
  have scale : 0 ≤ 2 * exp (-(2*p.P)) := by positivity
  refine (((plus.add minus).scale scale).mono (by fun_prop)
    (fun _ => sq_nonneg _) (by
      simpa using clip_point_exp (M := 2*p.P) (by linarith [p.P_pos]) (le_refl (1 : ℝ)))).bound.trans ?_
  rw [← two_mul, mul_mul_mul_comm, ← exp_add, show -(2*p.P)+p.P = -p.P by ring]
  -- `16 * P ^ 6000 ≤ P ^ 6001 ≤ exp P`, and `(δ / 2) ^ 2 = 4 / (16 * P ^ 6000)`.
  have h := (p.mul_P_pow_le (c := 16) (by norm_num) (a := 6000) (b := 6001) (by norm_num)).trans
    (p.P_pow_le_exp (by norm_num))
  have hP := mul_pos (by norm_num : (0 : ℝ) < 16) (pow_pos p.P_pos 6000)
  calc 2 * 2 * exp (-p.P) = 4 / exp p.P := by rw [exp_neg]; ring
    _ ≤ 4 / (16 * p.P ^ 6000) := div_le_div_of_nonneg_left (by norm_num) hP h
    _ = (δ p / 2) ^ 2 := by unfold δ; field_simp; norm_num

lemma Regular.dist_mesh (h : Regular p x) : dist x (mesh p x) ≤ δ p := by
  obtain ⟨lo, hi, step⟩ := grid_spec p
  refine (Rounding.rnd_error h.norm (grid p) x h.center).trans ?_
  rw [lo, hi]
  exact (add_le_add h.clip_dist step).trans_eq (add_halves _)

lemma Regular.cost_mesh (h : Regular p x) :
    ∀ᶠ w in 𝓝 (0:ℝ), 0 ≤ w →
      Bnd (dil w x) (dil w (mesh p x)) (δ p) (δ p * w^2) ∧
      Bnd (dil w (mesh p x)) (dil w x) (δ p) (δ p * w^2) := by
  have l : len x = len (mesh p x) := h.center.trans (mesh_len p h.norm x).symm
  have cap := mesh_cap p h.norm x
  have f := h.lower.trans (Bnd.of_le h.norm one_pos cap.2)
  have g : 0 ≤ shift (mesh p x) (p.P ^ 2) := le_shift_iff.mpr cap.1
  have g' := (Bnd.of_le h.norm one_pos g).trans h.upper
  filter_upwards [f.eventually g' h.norm l (δ_pos p) h.dist_mesh,
    g'.eventually f h.norm l.symm (δ_pos p) ((dist_comm ..).trans_le h.dist_mesh)]
    with w h₁ h₂ hw using ⟨h₁ hw, h₂ hw⟩

end OAI.NumberTheory.ShaFiniteness.Edge
