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

theorem getLensPage : LensPage o.out where
  lo_surj := by transfer_page F (@LensPage.lo_surj _ z _)
  hi_surj := by transfer_page F (@LensPage.hi_surj _ z _)
  dim_Lens_mass := by
    intro s t p k h1
    exact ((F.Lens s t p).dim.eq
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))))
      (@LensPage.dim_Lens_mass false z _ s t p k h1)
  lo_ey := by transfer_page F (@LensPage.lo_ey _ z _)
  ey_joint := by transfer_page F (@LensPage.ey_joint _ z _)
  le_lo_ker := by
    intro s t p k h1
    exact (((F.gentle_Y s p Mode.canon).roll (F.Y s p Mode.canon).top
      (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))).le (F.lo s t p).ker)
      (@LensPage.le_lo_ker false z _ s t p k h1)
  lo_ker_le := by
    intro s t p k h1
    exact ((F.lo s t p).ker.le
      ((F.gentle_Y s p Mode.canon).roll (F.Y s p Mode.canon).top
        (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has]))))
      (@LensPage.lo_ker_le false z _ s t p k h1)
  le_hi_ker := by transfer_page F (@LensPage.le_hi_ker _ z _)
  hi_ker_le := by transfer_page F (@LensPage.hi_ker_le _ z _)
  lo_ker_layer := by
    intro s t p k w h1 h2 h3
    exact (((F.lo s t p).ker.inf (F.resY s w p .canon).ker).le
      ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top
        (F.tune.fix_res (by trop [ρ.bigger, h1.low, h1.high, h1.has, h1.low.mono h2]))))
      (@LensPage.lo_ker_layer false z _ s t p k w h1 h2 h3)
  focus_comm := by transfer_page F (@LensPage.focus_comm _ z _)
  beam_comm := by transfer_page F (@LensPage.beam_comm _ z _)

theorem getDigitPage : DigitPage o.out where
  cut_vy := by transfer_page F (@DigitPage.cut_vy _ z _)
  cut_comp := by transfer_page F (@DigitPage.cut_comp _ z _)
  arc_on := by transfer_page F (@DigitPage.arc_on _ z _)
  arc_step := by transfer_page F (@DigitPage.arc_step _ z _)
  arc_shift := by transfer_page F (@DigitPage.arc_shift _ z _)
  arc_free_mass := by
    intro p x a b h1 h2 h3 h4 h5
    -- As in RC Drizzle
    have lim : 0 ≤ hlog (b/a) ∧ hlog (b/a) ≤ p.log := by
      standardize with h3 h4 h5
      have g := (one_le_div h3).mpr h4
      exact ⟨Real.log_nonneg g, Real.log_le_log (zero_lt_one.trans_le g)
        ((div_le_iff₀ h3).mpr (by rwa [mul_comm]))⟩
    exact ((F.gentle_Vy x p).free (F.arc p x a b).range F.fix_B
      (F.unit_mul (F.tune.fix_res (by trop [ρ.bigger]))))
      (@DigitPage.arc_free_mass false z _ p x a b h1 h2 h3 h4 h5)
  cut_arc := by transfer_page F (@DigitPage.cut_arc _ z _)
  arc_shift_vy := by transfer_page F (@DigitPage.arc_shift_vy _ z _)
  cut_shift_zero := by transfer_page F (@DigitPage.cut_shift_zero _ z _)
  ey_arc_surj := by transfer_page F (@DigitPage.ey_arc_surj _ z _)
  ey_prefix_eq := by
    intro s p x b e h h1 h2 h3 h4 h5 h6 h7 h8
    exact (((F.ey s p x).preimage
      ((F.fly s p .canon .canon (z.vertical p (z.powMat p e))).range.sup
        ((F.gentle_Y s p .canon).roll (F.Y s p .canon).top (F.tune.fix_res h7)))).eq
      (((F.arc p b s.a s.b).comp (F.cut p x b)).preimage
        ((F.gentle_Vy b p).roll (F.Vy b p).top (F.tune.fix_res h7))))
      (@DigitPage.ey_prefix_eq false z _ s p x b e h h1 h2 h3 h4 h5 h6 (F.mod h7) h8)
