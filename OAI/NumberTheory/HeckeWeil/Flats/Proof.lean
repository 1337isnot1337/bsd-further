/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Spec
import OAI.NumberTheory.HeckeWeil.Flats.Induction
import OAI.NumberTheory.HeckeWeil.Flats.Barrier
import OAI.NumberTheory.HeckeWeil.Flats.Stamp
import OAI.NumberTheory.HeckeWeil.Flats.Diag.Close
import OAI.NumberTheory.HeckeWeil.Flats.Press.Result
import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Strategy
import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Result
import OAI.NumberTheory.HeckeWeil.Flats.Euc.Orientation
import OAI.NumberTheory.HeckeWeil.Flats.Euc.MeshProof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Proof
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

public theorem api : API := by
  let := Laws.hwAssembled
  let := Speed.Box.boxAPI
  let := Speed.Assemble.speedAPI
  apply inductionAPI
  obtain ⟨p,h⟩ := Laws.plane ℚ
  exact ⟨p.pull (fun x => EuclideanSpace.single 0 (x 0)), by
    funext x y
    rw [Price.d_pull, h]
    simp [EuclideanSpace.dist_eq]⟩

end OAI.NumberTheory.HeckeWeil.Flats
