/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic

public import OAI.NumberTheory.BSD.RADCOM.C09.Spine
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Collision
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawService
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Service
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

namespace OAI.NumberTheory.BSD.RADCOM.C09
open Energy

/--
Equality of costs on lower-semicontinuous profiles suffices:
scaling is only needed there, and packets are lsc.
-/
private theorem scaling {G : QGroup} {h : Price G} (k : KernelPrice G) [k.Basic]
    (he : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    : ScalingLaw h := by
  constructor
  · intro P hP w _
    rw [he w hP]
    exact KernelPrice.Basic.lower hP w
  · intro P hP w _ z
    rw [he _ (hP.rt z), he w hP]
    exact KernelPrice.Basic.rt hP w z
  · intro P hP w _ r hr
    rw [he _ (hP.scale r), he w hP]
    exact KernelPrice.Basic.scale hP w hr

private theorem transfer {G : QGroup} {h : Price G} (k : KernelPrice G) {a : ℕ}
    (he : ∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k.cost w P)
    (pb : PacketBound a h) : PacketBound a k.cost := by
  obtain ⟨C,hC,hb⟩ := pb
  refine ⟨C, hC, ?_⟩
  intro p t ht
  rw [← he _ (p.lsc_profile G)]
  exact hb p ht

public theorem stage
    [EvalTheory] [Sheet.UPTheory] [C08.PhasePriceTheory] [C08.PriceTheory] [PhaseRF.CollisionThm]
    (arithmetic : OAI.NumberTheory.RankCircuits.Arithmetic) (energy : Statement.{1})
    [Weaver.Service] [Sky.LawService] [Sky.MatrixService] [C10.Room.Service]
    : Spine := by
  constructor
  intro E a hord W _ _ _ _ _ _ P G hG R htrace hready
  obtain ⟨F, h⟩ := hready
  have tapes := h.toPrefull.hasTapes
  have law := Rotation.rotor_law h.rotation_haar
  -- Form the ramp law once for this rotation. It rules out excess rank
  -- and controls the cost of constructing independent points.
  have hc := PhaseRF.CollisionThm.collision h
  have hs := scaling R.rotor.price h.toPrefull.h_eq_price
  let m : Model (W.evalBase P) G := ⟨R, _, _, hc, hs⟩
  have ramps := hord.ramps m hG.neg_one_mem htrace arithmetic.rh
  refine ⟨arithmetic.upper E a m hG.neg_one_mem htrace ramps, ?_⟩
  intro ha
  have bound := transfer R.rotor.price h.toPrefull.h_eq_price (energy ramps hG htrace hc hs)
  obtain ⟨L, S, link, masked, basic⟩ := Weaver.Service.exists_link hG R.rotor ha bound
  have laws := Sky.LawService.proveLaws link
  have matrix := Sky.MatrixService.proveMatrix S
  exact ⟨tapes, C10.Room.Service.exists_room hG R.rotor L S link⟩

end OAI.NumberTheory.BSD.RADCOM.C09
