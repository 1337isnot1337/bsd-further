/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus

/-!
# Bundle arrows have spans of arrows that pass

A target arrow f : A → B, with source and target bundles represented
by any chosen links, need not lift. But f∘g always lifts along
a lifting arrow g that is an iso (in target; the lifts needn't be!).
Indeed use the saturated graph.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]

public theorem BLink.span (a b : L.BLink) {f} (on : f :ₒ a.tgt ⟶ b.tgt) :
    ∃ c : L.BLink, ∃ g g' h, c.Arr a g g' ∧ c.Arr b h (f ⊚ g') ∧ g'.Iso := by
  have r := V.reg_graph on a.bundle_tgt b.bundle_tgt
  obtain ⟨X, k⟩ := (a.plus b).exists_recover r
  obtain ⟨iso, comm⟩ := on.iso_fst_of_im_eq_graph (V.mono_inc ..)
    (r.im_inc.trans (V.sat_graph on b.bundle_tgt))
  exact ⟨k.pre, _, _, _, (BLink.Arr.fst a b).comp k.inc,
    comm.symm ▸ (BLink.Arr.snd a b).comp k.inc, iso⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
