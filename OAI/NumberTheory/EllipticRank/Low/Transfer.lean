/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Rebase.Result
public import OAI.NumberTheory.EllipticRank.Low.PassTravel
public import OAI.NumberTheory.EllipticRank.Low.PassFocus
public import OAI.NumberTheory.EllipticRank.Low.PassSlot
public import OAI.NumberTheory.EllipticRank.Low.PassField

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

theorem pages [TrialPages z] (crew : Crew o.out) : TrialPages o.out where
  toSectionPage := F.getSectionPage crew
  toColdPage := F.getColdPage
  toFlightPage := F.getFlightPage
  toHotPage := F.getHotPage crew
  toTrayPage := F.getTrayPage
  toMaskPage := F.getMaskPage
  toDigitPage := F.getDigitPage
  toLensPage := F.getLensPage

theorem total (h : Total z) : Total o.out where
  ey₂_all := by transfer_page F h.ey₂_all
  pour_all := by transfer_page F (@h.pour_all)
  lo_all := by transfer_page F h.lo_all
  cost_all s p m := by
    have H := h.cost_all s p m
    rw [sq, abs_le] at H ⊢
    constructor
    · rw [← zero_sub]
      exact ((F.tune.zero.sub (F.unit_mul (F.fix_B.mul F.fix_B))).le (F.cost s p m))
        ((zero_sub _).trans_le H.1)
    · exact ((F.cost s p m).le (F.unit_mul (F.fix_B.mul F.fix_B))) H.2

theorem good {g : GridAction z.toSheets} {g' : GridAction o.out.toSheets}
    {U u} (h : GoodCut z g U)
    (m : ∀ x, (F.V x).Matches (z.restrict U x) (o.out.restrict u x))
    (ht : o.out.height u = 0)
    (k : ∀ A, u.image (o.out.track A) ≤ u)
    (l : ∀ M, u.image (g'.strut M) ≤ u) :
    GoodCut o.out g' u where
  den_le := bot_le
  ht := ht
  track := k
  strut := l
  dim_restrict {x} hx := by
    have H := h.dim_restrict hx
    rw [mul_comm] at H ⊢
    exact ((m x).dim.eq ((F.tune.fix_res (by trop [ρ.bigger])).times (m 1).dim)) H
  ev := by transfer_page F (@h.ev)
  br := by transfer_page F (@h.br)
  ey_image_dim {s p x} hs hp hx := by
    have H := h.ey_image_dim hs hp hx
    rw [mul_comm (Sheets.mass _ _)] at H ⊢
    exact ((((F.ey s p x).image (F.middle x p (m x))).dim).eq
      (F.fix_B.times ((F.tune.fix_res (by trop [ρ.bigger])).times (m 1).dim))) H
