/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Trio
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Archive
public import OAI.NumberTheory.RankCircuits.Freeze.Wind

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas


@[legal_def 1] abbrev Archive.helm (z : Archive) (s : Slot) := z.hawser.cold s

namespace Igneous.Freeze.Torch

variable {z : Archive} (T : Torch z) (s : Slot)

@[legal_def 2] def gun : Dial z.Spect (z.main.X s) := ⟨fun k => T.cold s (T.rock k), by legal⟩
@[legal_def 2]
def mast : Dial z.Spect (z.main.X s) := ⟨fun k => T.cold s (uniform (T.flag k)), by legal⟩
@[legal_def 2] def yaw : Dial z.Spect (z.main.X s) := ⟨fun k => T.cold s (T.pivot k), by legal⟩


variable {m : ℕˢ} (x : HP z.Spect (HFin m))

@[legal_def 2] abbrev roll (k : Steps z) := (z.helm s).move (T.gun s) x k
@[legal_def 2] abbrev swing (w) := (z.helm s).glide (T.gun s) x w


lemma swing_eq (w) : T.swing s x w = T.roll s x (tickMany w) := rfl

variable {s}

lemma rigged (hs : z.main.Live s) : Rigged (z.helm s) (T.cold s) where
  fuel := z.cold_fueled hs
  one := T.cold_one hs
  mul := T.cold_mul hs
  commute := T.cold_comm hs
  fits {P u v} hp hu hv h := by
    rw [T.cold_hom hs hu,T.cold_hom hs hv]
    have hp' := z.hawser.cheap (Hawser.fits_of_loads (by trop) (by trop) hp)
    have hb := (z.main.cheapB_vert _).mpr hp'
    change HX.Hom.comp _ _ = HX.Hom.comp _ _
    erw [← z.main.br_mul hs hb (hu.cheap T), ← z.main.br_mul hs (hv.cheap T) hb]
    exact congrArg _ (T.branch_hawser P u v h)

lemma trio (hs : z.main.Live s) :
    Trio (z.helm s) (T.gun s) (T.mast s) (T.yaw s) :=
  (T.rigged hs).trio T _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable {k : Steps z}

lemma mast_hom (hs : z.main.Live s) (hk : LoadsRaw k) :
    (T.mast s k).hom = z.main.ver s (T.vertical (T.flag k)) :=
  T.cold_uniform_hom hs (hk.safe_flag T)

lemma yaw_hom (hs : z.main.Live s) (k) :
    (T.yaw s k).hom = z.main.br s (T.branch (T.pivot k)) :=
  T.cold_hom hs (T.pivot_safe k)

end Igneous.Freeze.Torch

lemma Archive.helm_seat (z : Archive) (s : Slot) (P) :
    (z.helm s).seat P = z.main.ver s (z.hawser.map P) := rfl

end OAI.NumberTheory.RankCircuits
