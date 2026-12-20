/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Ambient.Score
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus
public import OAI.NumberTheory.RankCircuits.Prism
import OAI.NumberTheory.RankCircuits.Analytic.Step
import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Rebate
import OAI.NumberTheory.RankCircuits.Sharp.Gates
import OAI.NumberTheory.RankCircuits.W.Layers
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
import OAI.NumberTheory.RankCircuits.Sharp.Payload.Complete
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Spin
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Sensors
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Crown
import OAI.NumberTheory.RankCircuits.DeskTheory.Bloom
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

public section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp Spectrum
open Sharp.Protocols

theorem fees [PrismAPI] [WAPI] (host : Hospitality) :
    (∃ K0, 10^12 ≤ K0 ∧ Uniform K0) ∧ Zeta.RH ℚ := by
  obtain ⟨K,_,_,_,i,lift⟩ := common_field
  have tc : NumberField.IsTotallyComplex K := tc_of_i i
  obtain ⟨C,c,g⟩ := gates Tint.encoderLocal Encoder.digitSupply Encoder.layouts
  have pc := Studio.cutRate_pos C c
  let k := paint (Studio.cutRate C c) + 1
  have pk : 1 ≤ k := by unfold k paint; linarith [pc]
  let D := k + 8 * lint K + k * lint K ^ 6
  let K0 := max (D * 100000000) (10^12)
  have pd : D ≤ K0 / 100000000 := (le_div_iff₀ (by norm_num)).2 (le_max_left ..)
  have supply (F : Type) [Field F] [NumberField F] [IsGalois ℚ F]
      (j : ∃ x : F, x^2 = -1) {d} (h : ConcertHost F d) :
      Score h.desk.setup K0 ∧ Zeta.RH ℚ := by
    have tf : NumberField.IsTotallyComplex F := tc_of_i j
    obtain ⟨ι⟩ := lift j
    have l : Laws h.desk.setup :=
      @Laws.mk _ _ _ _ _ h.estate.probing h.estate.grading h.estate.angular h.estate.sensors
    have r := DeskTheory.Proof.harvest Zeta.basic h.desk.setup
    obtain ⟨a,b⟩ := Analytic.analyticStep F _ _ l r WPrism.rebates
    have e : Encoder.Engines h.desk.setup C := g F _ h.tripods _ l
    have s : Studio h.desk.setup ι C := ⟨c,e ι⟩
    have f (u : F →+* F) : Studio h.desk.setup u C := ⟨c,e u⟩
    have pack := Payload.packets pk pd (s.cut.payload pc le_rfl)
      (fun u => (f u).cut.payload pc le_rfl)
    exact ⟨⟨l,r,pack⟩,s.calibrate.2⟩
  obtain ⟨h⟩ := host K i 1
  exact ⟨⟨K0,le_max_right .., fun F _ _ _ j _ x => (supply F j x).1⟩,(supply K i h).2⟩

end OAI.NumberTheory.EllipticRank.Casting
