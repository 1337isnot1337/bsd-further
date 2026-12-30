/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum
public import OAI.NumberTheory.HeckeWeil.T.Width.Hub
public import OAI.NumberTheory.HeckeWeil.T.Score.Joint
public import OAI.NumberTheory.HeckeWeil.T.Volume.Sum
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Endpoint

/-!
# Panel theorem

Apply the word construction on the actual alphabet of the layout leg.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open OAI.NumberTheory.HeckeWeil T QBox Filter Real
open scoped Topology

noncomputable section

public theorem panelAPI : PanelAPI where
  panels := by
    have low (p : ℕ) : ∀ᶠ n : ℕ in atTop, height n ≤ min (eps p) 0.00001 := by
      have t := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      exact (t.const_div_atTop 1).eventually (ge_mem_nhds (by unfold eps; positivity))
    choose N h using fun p => Filter.eventually_atTop.1 (low p)
    refine ⟨N, fun q hq => ?_⟩
    exact WordPanel.endpoints (q := q) (h _ _ hq)

end
end OAI.NumberTheory.BSD.RADCOM.Sep
