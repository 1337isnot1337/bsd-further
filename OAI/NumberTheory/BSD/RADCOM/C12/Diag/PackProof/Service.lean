/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Slice
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Stable

/-! For a free ultrafilter, price sets are closed. This gives closedness of
graphs and, for a neutral pack, of its witness set. -/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh

universe u

public instance family {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] (F : W.Strong V) (L : Joint U V D) :
    Family F L :=
  ⟨closed_price_pf⟩

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
