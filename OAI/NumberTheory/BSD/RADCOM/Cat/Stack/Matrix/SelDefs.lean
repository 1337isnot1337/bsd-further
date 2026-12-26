/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

/-! Selecting or scattering coordinates of columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob

variable {C : Sheet} (W : C.Ob) {ι κ : Type*} [Finite ι] [Finite κ]

def sel (f : κ → ι) : C.Arr :=
  (W.colsStack κ).lift (W.cols ι) (fun i => (W.colsStack ι).pr (f i))

/-- Covariant counterpart of `sel`; add entries mapped to the same target. -/
def scatter (f : ι → κ) : C.Arr :=
  (W.colsStack ι).desc (W.cols κ) (fun i => (W.colsStack κ).inc (f i))

variable (f : κ → ι)

theorem sel_on : W.sel f :ₒ W.cols ι ⟶ W.cols κ := ⟨rfl, rfl⟩

variable {α : Type*} {S T : Finset α}

/-- Restrict to a subset. -/
abbrev colsRes (h : S ⊆ T) : C.Arr := W.sel (Set.inclusion (show (S : Set α) ⊆ T from h))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
