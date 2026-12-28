/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt

/-! Typing for column operations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}
open scoped Classical

namespace Arr
variable (f : C.Arr) (ι : Type*) [Finite ι]

@[simp, wt] theorem src_cols : (f.cols ι).src = f.src.cols ι := rfl
@[simp, wt] theorem tgt_cols : (f.cols ι).tgt = f.tgt.cols ι := rfl

end Arr

namespace Ob

attribute [wt] colsStack_total colsStack_part

variable (X Y : C.Ob) (ι κ : Type*) [Finite ι] [Finite κ]

section
variable {ι κ} {K : Type*} [Field K] [C.Linear K] (M : Matrix ι κ K) (f : ι → K)

theorem mtrx_on : X.mtrx M :ₒ X.cols κ ⟶ X.cols ι := ⟨rfl,rfl⟩

@[simp, wt] theorem src_mtrx : (X.mtrx M).src = X.cols κ := rfl
@[simp, wt] theorem tgt_mtrx : (X.mtrx M).tgt = X.cols ι := rfl

theorem col_on : X.col f :ₒ X ⟶ X.cols ι := ⟨rfl,rfl⟩

end

variable [C.Tensor]

@[wt] theorem rowsTensor_le_full [C.Rectangle] (U V : C.Cut) :
    X.rowsTensor Y ι κ U V ≤ ((X * Y).cols (ι × κ)).full :=
  (X.tensorJoin Y ι κ).map_le_full _

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
