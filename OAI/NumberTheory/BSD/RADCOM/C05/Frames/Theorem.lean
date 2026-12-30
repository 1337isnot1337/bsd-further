/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Defs
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Gain
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Select

namespace OAI.NumberTheory.BSD.RADCOM.Frames

universe u v w

public theorem frames : Claim.{u, v, w} := by
  intro l hl κ A valid g hi
  let u : Line := ⟨l, hl⟩
  obtain ⟨m, p, hp⟩ := (hi.strong u).central
  obtain ⟨q, hq⟩ := hp.ready
  obtain ⟨M, hM⟩ := hq.select
  refine ⟨_, M, hq.alpha_pos, fun m _ S hs => ?_⟩
  obtain ⟨v, f, hv, W, hW, out⟩ := hM m S hs
  exact ⟨v, f, hv, _, W, hW, out⟩

end OAI.NumberTheory.BSD.RADCOM.Frames
