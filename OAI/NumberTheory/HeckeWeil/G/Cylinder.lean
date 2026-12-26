/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.WebConvolution
public import OAI.NumberTheory.HeckeWeil.AR.Scores
import OAI.NumberTheory.HeckeWeil.AR.ProductProof

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter Web

variable {F : Frame} {W : Web F} [Lat W] {A B : F} [AllTight W]

/-- Displacement from the origin is the case of two zero starting points. -/
lemma displ_ten [TrivialCenter W] (x : W A) (y : W B) :
    displ 0 (x ⊗ᵍ y) = (displ 0 x).conv (displ 0 y) := by
  letI := productDisplAPI.{1}
  rw [← ten_zero, displ_ten_pair]

variable [Conic W]
variable [RecognitionAPI.{1}] [CutAPI.{1}]
attribute [local instance] recognized

lemma ind_cut_ten_zero (x : W A) (a : ℝ) :
    ind (cut (x ⊗ᵍ W.o B) a) = ind (cut x a) ⊗ᵍ W.o B := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_clip_cut x a).gten (tendsto_const_nhds (x := W.o B)) using 1
  ext
  simp [o, clip, anchor, ← ten_dil, Lat.shift_ten, Lat.inf_ten, Lat.sup_ten]

lemma ind_cut_zero_ten (y : W B) (a : ℝ) :
    ind (cut (W.o A ⊗ᵍ y) a) = W.o A ⊗ᵍ ind (cut y a) := by
  apply tendsto_nhds_unique (tendsto_clip_cut _ _)
  convert (tendsto_const_nhds (x := W.o A)).gten (tendsto_clip_cut y a) using 1
  ext
  simp [o, clip, anchor, ← ten_dil, ten_shift, ten_inf, ten_sup]

end OAI.NumberTheory.HeckeWeil.G
