/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Preflight

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

variable [Pages z]

theorem getFlightPage : FlightPage o.out where
  flies_zero := by transfer_page F (@FlightPage.flies_zero _ z _)
  flies_add := by transfer_page F (@FlightPage.flies_add _ z _)
  flies_neg := by transfer_page F (@FlightPage.flies_neg _ z _)
  flies_mul := by transfer_page F (@FlightPage.flies_mul _ z _)
  flies_res := by transfer_page F (@FlightPage.flies_res _ z _)
  flies_ok h := z.flies_ok (F.flies.mpr h)
  flies_sep := by transfer_page F (@FlightPage.flies_sep _ z _)
  flies_coherent := by transfer_page F (@FlightPage.flies_coherent _ z _)
  flies_twist := by transfer_page F (@FlightPage.flies_twist _ z _)
  sub_shape := by transfer_page F (@FlightPage.sub_shape _ z _)
  sub_sep := by transfer_page F (@FlightPage.sub_sep _ z _)
  sub_ratio := by transfer_page F (@FlightPage.sub_ratio _ z _)

theorem getHotPage (crew : Crew o.out) : HotPage o.out where
  free_Y_mass := by
    intro s p m h1 h2 h3
    exact ((F.gentle_Y s p m).free (F.Y s p m).top F.fix_B
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@HotPage.free_Y_mass false z _ s p m h1 h2 h3)
  resY_self := by transfer_page F (@HotPage.resY_self _ z _)
  resY_comp := by transfer_page F (@HotPage.resY_comp _ z _)
  resY_surj_canon := by transfer_page F (@HotPage.resY_surj_canon _ z _)
  resY_surj_thick := by transfer_page F (@HotPage.resY_surj_thick _ z _)
  resY_ey := by transfer_page F (@HotPage.resY_ey _ z _)
  radY_on := by transfer_page F (@HotPage.radY_on _ z _)
  resY_radY := by transfer_page F (@HotPage.resY_radY _ z _)
  radY_rank_mass := by
    intro s p m a b h1 h2 h3 h4
    exact (((F.radY s p m b).sub (F.radY s p m a)).range.dim.eq
      (F.fix_B.times (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))))
      (@HotPage.radY_rank_mass false z _ s p m a b h1 h2 h3 h4)
  ey_surj := by transfer_page F (@HotPage.ey_surj _ z _)
  ey_vy := by transfer_page F (@HotPage.ey_vy _ z _)
  fly_one := by transfer_page F (@HotPage.fly_one _ z _)
  fly_add := by transfer_page F (@HotPage.fly_add _ z _)
  fly_mul := by transfer_page F (@HotPage.fly_mul _ z _)
  resY_fly := by transfer_page F (@HotPage.resY_fly _ z _)
  radY_fly := by transfer_page F (@HotPage.radY_fly _ z _)
  fly_mask_le := crew.fly_mask_le
  Y_off := crew.Y_off
  powY_range_le := by
    intro s p m e h h1 h2 h3 h4 h5
    exact (((F.fly s p m m (z.vertical p (z.powMat p e))).range).le
      ((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res h4)))
      (@HotPage.powY_range_le false z _ s p m e h h1 h2 h3 (F.mod h4) h5)
  le_powY_range := by
    intro s p m e h h1 h2 h3 h4 h5
    exact (((F.gentle_Y s p m).roll (F.Y s p m).top (F.tune.fix_res h4)).le
      ((F.fly s p m m (z.vertical p (z.powMat p e))).range))
      (@HotPage.le_powY_range false z _ s p m e h h1 h2 h3 (F.mod h4) h5)
  cost_canon := by transfer_page F (@HotPage.cost_canon _ z _)
  cost_twist_mass := by
    intro s p m e h1 h2 h3 h4
    exact ((F.cost s p (m.twist e)).eq
      ((F.cost s p m).sub (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))))
      (@HotPage.cost_twist_mass false z _ s p m e h1 h2 h3 h4)
  dim_changeY_mass := by
    intro s p m n h1 h2 h3 h4 h5
    exact (((F.fly s p m n 1).range.dim).eq
      ((F.fix_B.times (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger])))).sub
        ((F.cost s p n).sub (F.cost s p m))))
      (@HotPage.dim_changeY_mass false z _ s p m n h1 h2 h3 h4 (F.flies.mpr h5))
