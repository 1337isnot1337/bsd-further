/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Law

/-!
# Volume geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {g : Gen K R}

namespace Law

variable (L : Law Site C) (r : ℝ)

lemma vol_convex (hg : g.Full)
    {s t u} (hs : g.view.Score s) (ht : g.view.Score t) (hu : g.view.Score u)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (he : u = a • s + b • t) :
    L.vol r (g.rescore u hu) ≤ a * L.vol r (g.rescore s hs) + b * L.vol r (g.rescore t ht) := by
  subst u
  refine le_of_tendsto_of_tendsto' (L.net_lim r (g := g.rescore _ hu) hg)
    (((L.net_lim r (g := g.rescore _ hs) hg).const_mul a).add
      ((L.net_lim r (g := g.rescore _ ht) hg).const_mul b)) fun J => ?_
  have bound : L.price.hubReal r (g.rescore _ hu) J ≤
      a * L.price.hubReal r (g.rescore _ hs) J + b * L.price.hubReal r (g.rescore _ ht) J :=
    L.price.real_convex (Ctx.sep_place g r (hub J))
      (Ctx.sc_place (g.rescore _ hs) ..) (Ctx.sc_place (g.rescore _ ht) ..) g.tensor ha hb hab
  -- Both scores pay the same rent at this hub.
  obtain rfl : a = 1 - b := by linarith
  unfold net hubReal
  linarith only [bound]

end Law

end OAI.NumberTheory.HeckeWeil.T
