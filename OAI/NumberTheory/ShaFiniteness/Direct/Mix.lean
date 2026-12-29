/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Direct.Blocks
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps
import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-!
# Mixing and grading flags

These definitions handle arbitrary finite direct decompositions; in particular
ones coming from coordinate projectors in the spectator ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Blocks
open OAI.NumberTheory.HeckeWeil.AR

universe u
variable {L : Type u} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

section
variable [FTh L]

/-- Cutwise splitting. -/
def Fits (x : F L) : Prop := ∀ t, b.Split (cut x t)

/-- Assemble a blockwise choice. The fit condition on inputs is not required. -/
def mix (x : ι → F L) : F L := assemble (F L) (fun t => b.glue fun i => cut (x i) t)

/-- Scalar scores per block. -/
def flag (s : ι → ℝ) : F L := b.mix fun i => anchor (s i)

/-- Grade in block order. -/
def grF [LinearOrder ι] (x : F L) : F L := pushF b.grade x
end

private lemma push_glue :
    Push 1 (fun A : WProd (fun _ : ι => L) (fun _ => ⟨1, one_pos⟩) => b.glue A) where
  nonneg := zero_le_one
  bot := b.split_bot
  top := b.split_top
  gap_le A C := by
    rw [one_mul, WProd.gap_eq, (b.split_glue A).gap_eq (b.split_glue C)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [one_mul, b.block_inf_glue A i, b.block_inf_glue C i]
    exact gap_inf_left_le _ _ _

variable [FTh L]

lemma cut_mix (x : ι → F L) (t : ℝ) :
    cut (b.mix x) t = b.glue fun i => cut (x i) t := by
  -- A family of cuts is a filtration on the product with unit weights.
  let g (t : ℝ) := WProd.mk (w := fun _ => ⟨1, one_pos⟩) (L := fun _ : ι => L)
    fun i => cut (x i) t
  have hg : IsFil g := (WProd.isFil_iff g).mpr fun i => isFil_cut (x i)
  exact congrFun (cut_assemble (b.push_glue.isFil hg)) t

lemma fits_mix (x : ι → F L) : b.Fits (b.mix x) := by
  intro t; rw [cut_mix]; apply split_glue

lemma fits_flag (s : ι → ℝ) : b.Fits (b.flag s) := b.fits_mix _

lemma cut_flag (s : ι → ℝ) (t : ℝ) : cut (b.flag s) t = b.mask {i | t ≤ s i} := by
  classical
  simp [flag, cut_mix, cut_anchor, mask_eq_glue]

@[simp] lemma fits_anchor (t : ℝ) : b.Fits (anchor t) := by
  intro _; rw [cut_anchor]; split <;> simp

lemma Fits.mix_const {b : Blocks L ι} {x} (hx : b.Fits x) : b.mix (fun _ => x) = x :=
  cut_ext fun t => (cut_mix ..).trans (hx t)

end OAI.NumberTheory.ShaFiniteness.Blocks
