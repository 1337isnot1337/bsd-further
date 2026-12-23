/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Pixel
import OAI.NumberTheory.BSD.RADCOM.C06.Euler.CutGram

/-!
# Pixel service by rank Gram valuation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

theorem Pixel.rule [Pen.Laws] [Eul.GramTheory] {T : Tower} [T.Laws] {W : Coh} [W.Linear KB]
    {F : Pen T W.G} {Y : Tests T W.G} {X l r} (p : Pixel F X l r) (f : F.Fine) (y : Y.Good) :
    PixelRule F Y X l r :=
  pixelRule y
    {
      mono f x z hb l := y.gram_sub_mono f x z l hb
      quot f x b := y.gram_quot f x b
      sup f x z hi _ b := eq_sub_iff_add_eq.mpr (y.gram_sub_sup_inf f x z hi b)
    }
    f p

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
