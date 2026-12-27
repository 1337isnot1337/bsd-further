/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Grid operations

Applying a functor or tensoring with an object, subobjects, quotient objects,
and direct sums. See `Defs` for reindexing, `UL` for ultralimits.
The component formulas follow from the edge cases of the common constructor `make`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

/-- Block diagonal of a family of arrows. -/
def Sheet.StackShape.block {C : Sheet} {ι : Type*} [Finite ι] (s : C.StackShape ι) (f : ι → C.Arr)
    : C.Arr :=
  (s.make (fun i => (f i).src)).diag (s.make (fun i => (f i).tgt)) f

namespace C05

variable {T : Tower} {C D : Sheet}

namespace Grid

variable (W : Grid T C)

/-- Apply a functor. -/
@[simps! X d]
def map (φ : C.Map D) : Grid T D := make (fun F A => φ.ob (W.X F A)) (fun e => φ.arr (W.arrow e))

@[simps! X d res]
def tensorLeft [C.Tensor] (X : C.Ob) : Grid T C :=
  make (fun F A => X * W.X F A) (fun e => X.id * W.arrow e)

@[simps! X d mark res]
def tensorRight [C.Tensor] (X : C.Ob) : Grid T C :=
  make (fun F A => W.X F A * X) (fun e => W.arrow e * X.id)

@[simps! X d mark res]
def sub [C.Reg] (U : Face → HMat ℕ → C.Cut) : Grid T C :=
  make
    (fun F A => (W.X F A).sub (U F A))
    (fun e => (W.arrow e).subMap (U e.srcF e.srcA) (U e.tgtF e.tgtA))

@[simps! X d mark res]
def quot [C.Coker] (U : Face → HMat ℕ → C.Cut) : Grid T C :=
  make
    (fun F A => (W.X F A).quot (U F A))
    (fun e => (W.arrow e).quotMap (U e.srcF e.srcA) (U e.tgtF e.tgtA))

def incl [C.Reg] (U : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Arr :=
  (W.X F A).incl (U F A)

def proj [C.Coker] (U : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Arr :=
  (W.X F A).proj (U F A)

section Stack
variable {ι : Type*} [Finite ι]

/-- Stacks used in `Grid.stack`. -/
def stackAt (s : C.StackShape ι) (Z : ι → Grid T C) (F : Face) (A : HMat ℕ) : C.Stack ι :=
  s.make (fun i => (Z i).X F A)

/-- Pointwise coproduct. -/
@[simps! res]
def stack (s : C.StackShape ι) (Z : ι → Grid T C) : Grid T C :=
  make (fun F A => (stackAt s Z F A).total) (fun e => s.block fun i => (Z i).arrow e)

end Stack

/-! ## Unfolding lemmas -/

theorem map_arrow (φ : C.Map D) (e) : (W.map φ).arrow e = φ.arr (W.arrow e) := by
  rw [map, make_arrow]

theorem tensorLeft_arrow [C.Tensor] (X : C.Ob) (e) :
    (W.tensorLeft X).arrow e = X.id * W.arrow e := by
  rw [tensorLeft, make_arrow]

theorem tensorRight_arrow [C.Tensor] (X : C.Ob) (e) :
    (W.tensorRight X).arrow e = W.arrow e * X.id := by
  rw [tensorRight, make_arrow]

theorem sub_arrow [C.Reg] (U : Face → HMat ℕ → C.Cut) (e)
    : (W.sub U).arrow e = (W.arrow e).subMap (U e.srcF e.srcA) (U e.tgtF e.tgtA) := by
  rw [sub, make_arrow]

theorem quot_arrow [C.Coker] (U : Face → HMat ℕ → C.Cut) (e)
    : (W.quot U).arrow e = (W.arrow e).quotMap (U e.srcF e.srcA) (U e.tgtF e.tgtA) := by
  rw [quot, make_arrow]

theorem stack_arrow {ι : Type*} [Finite ι] (s : C.StackShape ι) (Z : ι → Grid T C) (e) :
    (stack s Z).arrow e = s.block (fun i => (Z i).arrow e) := by
  rw [stack, make_arrow]

end Grid

/-- Apply a (strict monoidal) functor. -/
def PadGrid.map (W : PadGrid T C) (φ : C.Map D) : PadGrid T D where
  grid s := (W.grid s).map φ
  mul s t F G A B := φ.arr (W.mul s t F G A B)

end C05
end OAI.NumberTheory.BSD.RADCOM
