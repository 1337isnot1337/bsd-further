/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-! Typing rules for stack calculus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}

attribute [wt] Ob.src_sum Ob.tgt_sum Ob.src_sumAll Ob.tgt_sumAll
attribute [wt] stack_part

namespace Stack

attribute [wt] src_inc tgt_inc src_pr tgt_pr src_lift tgt_lift src_desc tgt_desc
attribute [wt] src_diag tgt_diag src_mat tgt_mat src_compare tgt_compare
attribute [wt] pack_mem box_le_full mono_inc epi_pr iso_compare
attribute [wt] reindex_total reindex_part zero_total unique_total unique_part single_total
  single_part pair_total pair_part plus_total plus_part

variable [Finite ι] [Finite κ] (s t : C.Stack ι) {f : ι → C.Arr}

@[wt] theorem mono_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hm : ∀ i, (f i).Mono) : (s.diag t f).Mono :=
  (s.mono_diag_iff t hf).mpr hm

@[wt] theorem iso_diag (hf : ∀ i, f i :ₒ s.part i ⟶ t.part i)
    (hm : ∀ i, (f i).Iso) : (s.diag t f).Iso :=
  (s.iso_diag_iff t hf).mpr hm

@[wt] theorem stack_part_apply (X : ι → C.Ob) (i : ι) : (stack X).part i = X i := rfl

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
