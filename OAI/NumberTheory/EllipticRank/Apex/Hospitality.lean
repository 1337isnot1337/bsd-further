/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Ambient.Host
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
import OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField
import OAI.NumberTheory.EllipticRank.Apex.Leak.Spirit
import OAI.NumberTheory.EllipticRank.Apex.Relay.Call
import OAI.NumberTheory.EllipticRank.Apex.Bank.FromScene

public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum

/-- Supplies one host (costs, desk, etc.) with activation in every
normalization. The main Apex deliverable; uses arenas over two. -/
theorem hospitality [WAPI] (h : BSD.RADCOM.TPM.Theorem) : Casting.Hospitality := by
  intro K _ _ _ hi d
  have := Sharp.Protocols.tc_of_i hi
  obtain ⟨D, boards⟩ := h.1 (EuclideanSpace ℝ (Housing.Axis d))
  obtain ⟨B⟩ := boards K
  obtain ⟨T⟩ := h.2 B (Ultrafilter.of Filter.atTop) (Ultrafilter.of_le _)
  obtain ⟨C,f⟩ := from_formula T.formula
  choose R bank using f
  obtain ⟨k,⟨e⟩⟩ := DeskTheory.Proof.exists_estate (C := C) R
  let v : FinEmb K Beacon.two := Classical.ofNonempty
  exact ⟨{
    scene := D.S
    costs := C
    desk := k
    chart := D.a
    tripods := D.tripods
    estate := e
    spirit := fun _ _ => by
      apply Call.spirit
      exact call (bank _ v)
  }⟩

end OAI.NumberTheory.EllipticRank.Apex
