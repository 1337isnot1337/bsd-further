/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Grading
public import OAI.NumberTheory.HeckeWeil.EN.Parallel
public import OAI.NumberTheory.HeckeWeil.EN.Tensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter AR

variable {s : Scale} {G : Geo s} {A B : Reg s}
variable {t : ℝ}

section
variable (G) (A B)

@[simp] lemma reading_zero : reading G A B 0 = 0 := by simp [reading]

lemma dist_reading (t u : ℝ) :
    dist (reading G A B t) (reading G A B u) = |t - u| * Real.sqrt A.rate := by
  simp [reading, dist_anchor, G.rate_eq, mul_comm]

lemma size_reading (t : ℝ) :
    size (reading G A B t) = |t| * Real.sqrt A.rate := by
  simpa [size] using dist_reading G A B t 0

lemma size_sq_reading (t : ℝ) :
    size (reading G A B t) ^ 2 = A.rate * t ^ 2 := by
  rw [size_reading, mul_pow, Real.sq_sqrt A.rate_nonneg, sq_abs, mul_comm]

@[simp] lemma len_reading (t : ℝ) : len (reading G A B t) = A.rate * t := by
  simp [reading, G.rate_eq]

/-- The full reading line, including the negative parameters. -/
def readingLine : Extract.Line (G (A ×ₑ B)) (Real.sqrt A.rate) where
  pt := reading G A B
  zero := reading_zero G A B
  speed := dist_reading G A B

/-- The positive end of the reading line. -/
def readDir : Tits (G (A ×ₑ B)) := (readingLine G A B).dir

lemma readDir_apply (ht : 0 ≤ t) : readDir G A B t = reading G A B t :=
  (readingLine G A B).dir_apply ht

end

lemma heat_eq_flow (x : G (A ×ₑ B)) (t : ℝ) :
    heat x t = flow (readDir G A B) x t := by
  unfold heat flow
  unfold limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [readDir_apply _ _ _ hu]

end OAI.NumberTheory.HeckeWeil.Ent
