/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.Analytic.HW

import OAI.NumberTheory.EllipticRank.Production
import OAI.NumberTheory.EllipticRank.Desk.Premium
import OAI.NumberTheory.EllipticRank.Down.Test
import OAI.NumberTheory.RankCircuits.SQ.Transfer.Close
import OAI.NumberTheory.RankCircuits.SQ.Book.Tight
import OAI.NumberTheory.RankCircuits.WFlags.Honor
import OAI.NumberTheory.RankCircuits.SQ.Endgame.Close
import OAI.NumberTheory.RankCircuits.SQ.VF.Close
import OAI.NumberTheory.RankCircuits.VF.Forge.Solver
import OAI.NumberTheory.RankCircuits.MW.Breeze.Coupons
import OAI.NumberTheory.EllipticRank.Oscillator.Completion
import OAI.NumberTheory.RankCircuits.Tunnel.Stand
import OAI.NumberTheory.RankCircuits.Place.Complete

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

public theorem arithmetic (haar : HW.HaarTraces) : Arithmetic := by
  have := placeAPI
  obtain ⟨rh, setup⟩ := production Desk.luxury
  have := SQ.soundness
  have := SQ.tight
  have := SQ.passagePlus
  have := SQ.Eng.engine
  have := SQ.vfSweep
  have := VF.Forge.solver
  have := Tunnel.stood
  exact Down.arithmetic haar rh setup (fun h => Down.activate h) MW.Breeze.coupons

end OAI.NumberTheory.EllipticRank
