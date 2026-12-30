/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.GradeLimit
public import OAI.NumberTheory.HeckeWeil.EN.HeatAction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter Topology AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

lemma grade_tensor (x : G A) (y : G B) : grade (x ⊗ₑ y) = (x, y) := by
  have h := grade_bound (x ⊗ₑ y) le_rfl x y
  rw [heat_time_zero, shift_zero, dist_self, dist_le_zero, tensor_inj] at h
  exact Prod.ext h.1 h.2

section
variable (x y : G (A ×ₑ B))

lemma grade_dist :
    dist (grade x).1 (grade y).1 ^ 2 + dist (grade x).2 (grade y).2 ^ 2 ≤ dist x y ^ 2 := by
  refine le_of_tendsto' ((((tendsto_grade x).fst_nhds.dist (tendsto_grade y).fst_nhds).pow 2).add
    (((tendsto_grade x).snd_nhds.dist (tendsto_grade y).snd_nhds).pow 2)) ?_
  intro t
  simp only [gradeApprox, dist_shift]
  exact (dist_sq_split ..).trans (pow_le_pow_left₀ dist_nonneg (dist_heat ..) _)

lemma lipschitz_grade : LipschitzWith 1 (grade : G (A ×ₑ B) → _) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
  refine max_le ?_ ?_
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (grade_dist x y)) dist_nonneg
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (grade_dist x y)) dist_nonneg

@[fun_prop] lemma continuous_grade : Continuous (grade : G (A ×ₑ B) → _) :=
  lipschitz_grade.continuous

lemma grade_len :
    len (grade x).1 + len (grade x).2 = len x := by
  rw [← len_tensor]
  apply len_eq_of_dist_anchor_le rfl
  intro t
  simpa only [heat_time_zero, shift_zero, tensor_anchor] using
    grade_bound x le_rfl (anch G A t) (anch G B t)

end

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
