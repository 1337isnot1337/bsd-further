/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR
universe u
variable {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
variable (b : Blocks L ι) [FlagTheory.{u}]

variable [LinearOrder ι]

omit [FlagTheory.{u}] in
lemma grade_grade : Grade 1 b.grade where
  nonneg := zero_le_one
  top := b.split_top.grade
  mono := b.mono_grade
  len_eq _ := by rw [len_grade, one_mul]

lemma cut_grF (x : F L) (t : ℝ) : cut (b.grF x) t = b.grade (cut x t) :=
  b.grade_grade.toPush.cut_push x t

lemma fits_grF (x : F L) : b.Fits (b.grF x) := by
  intro t
  rw [cut_grF]
  apply split_grade

lemma Fits.grF {b : Blocks L ι} {x} (hx : b.Fits x) : b.grF x = x :=
  cut_ext fun t => (b.cut_grF ..).trans (hx t).grade

lemma mono_grF : Monotone b.grF :=
  b.grade_grade.toPush.push_mono

lemma dist_sq_grF (x y : F L) : dist (b.grF x) (b.grF y) ^ 2 ≤ dist x y ^ 2 :=
  (b.grade_grade.toPush.dist_push_sq_le x y).trans_eq (one_mul _)

variable (s : ι → ℝ) (T : F L → F L)

/-- One descent step with offset `s`. -/
def step (x : F L) :=
  b.add (b.grF (halfChord (b.add x s) (T (b.add x s)))) (-s)

lemma add_step (x : F L) :
    b.add (b.step s T x) s = b.grF (halfChord (b.add x s) (T (b.add x s))) := by
  rw [step, add_add, neg_add_cancel, (b.fits_grF _).add_zero]

lemma mono_step (h : Monotone T) : Monotone (b.step s T) :=
  fun _ _ le => b.mono_add _ (b.mono_grF (chord_mono (b.mono_add _ le) (h (b.mono_add _ le)) _))

lemma step_anchor (t : ℝ) (h : T (shift (b.flag s) t) = shift (b.flag s) t) :
    b.step s T (anchor t) = anchor t := by
  rw [← add_anchor] at h
  rw [step, h, halfChord_self, (b.fits_add _ _).grF,
    add_add, add_neg_cancel, (b.fits_anchor _).add_zero]

end OAI.NumberTheory.ShaFiniteness.Blocks
