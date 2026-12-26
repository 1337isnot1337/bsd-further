/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Cross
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

theorem getSectionPage (crew : Crew o.out) : SectionPage o.out where
  unit_nonneg := by rw [F.one]; exact zero_le_one
  dim_V_mass := by
    intro x h1
    exact ((F.V x).dim.eq (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@SectionPage.dim_V_mass false z _ x h1)
  dim_V_bound_mass := by
    intro x
    exact ((F.V x).dim.le (F.unit_mul F.fix_B)) (@SectionPage.dim_V_bound_mass false z _ x)
  ht_v := crew.ht_v
  ht_den := by have := o.out.g_small; exact o.out.Q.ht_isWeight.bot
  vx_desc := crew.vx_desc
  vy₂_desc := crew.vy₂_desc
  slice_vy := by
    intro p x y A h k
    change Mounts (o.out.vy₂ p x y A) (o.out.vy p x y A) (o.out.slice x p) (o.out.slice y p)
    have m : Mounts (z.vy₂ p x y A) (z.vy p x y A) (z.slice x p) (z.slice y p) :=
      z.slice_vy h (F.pass k)
    refine Sends.atHigh F.tune (m) ?_
    aesop (rule_sets := [relay]) (config := { enableSimp := false })
  vx_radix := by transfer_page F (@SectionPage.vx_radix _ z _)

theorem getColdPage : ColdPage o.out where
  ev_self := by transfer_page F (@ColdPage.ev_self _ z _)
  ev_pi_dim_mass := by
    intro x I _ s hx ls hs apart
    have : z.G.Small I := F.tune.obs.small I
    exact (Portal.pi_rank (fun i => F.ev (s i) x)).eq
      (F.unit_mul ((F.tune.fix_res (a := x) (by trop [ρ.bigger])).min
        (F.tune.fix_sum_res (g := fun i => (s i).mu) (by legal)
          (fun i => by trop [ρ.bigger,hs i]))))
      (z.ev_pi_dim_mass hx ls hs apart)
  br_one := by transfer_page F (@ColdPage.br_one _ z _)
  br_add := by transfer_page F (@ColdPage.br_add _ z _)
  br_mul := by transfer_page F (@ColdPage.br_mul _ z _)
  br_full := by transfer_page F (@ColdPage.br_full _ z _)
  ev_vx := by transfer_page F (@ColdPage.ev_vx _ z _)
  res_ev := by transfer_page F (@ColdPage.res_ev _ z _)
  res_br := by transfer_page F (@ColdPage.res_br _ z _)
  rad_on := by transfer_page F (@ColdPage.rad_on _ z _)
  rad_rank_mass := by
    intro s l r h1 h2
    exact (((F.rad s r).sub (F.rad s l)).range.dim.eq
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@ColdPage.rad_rank_mass false z _ s l r h1 h2)
  res_rad := by transfer_page F (@ColdPage.res_rad _ z _)
  rad_br := by transfer_page F (@ColdPage.rad_br _ z _)
