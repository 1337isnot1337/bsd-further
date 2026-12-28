/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Amp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.C11.Power.Power
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

namespace OAI.NumberTheory.BSD.RADCOM
open Finset Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Sheet.Fil.Valid
variable {C : Sheet} {γ : Type} [Finite γ] {f : C.Fil γ}

private theorem len_cell [C.Length] (hf : f.Valid) (i : γ)
    : len (f.hi i) - len (f.lo i) = (f.stack.part i).rk := by
  rw [← hf.obj]
  exact (hf.cell i).rk_obj.symm

variable [C.Tensor] [C.Rectangle] [C.Length] [C.Ab] [C.Biexact] [C.ProductLength]

/-- Mass in the power filtration is the product of the component masses. -/
public theorem power_mass (hf : f.Valid) {I : Type} [Fintype I] [Nonempty I] (x : I → γ) :
    len ((f.power I).hi x) - len ((f.power I).lo x) =
      ∏ i, (len (f.hi (x i)) - len (f.lo (x i))) := by
  rw [(hf.power I).len_cell, power_stack, Stack.word, Stack.tensors_part,
    map_ten' Ob.rk Ob.rk_one Ob.rk_mul, ten_eq_prod]
  exact prod_congr rfl fun i _ => (hf.len_cell _).symm

end Sheet.Fil.Valid

end OAI.NumberTheory.BSD.RADCOM
