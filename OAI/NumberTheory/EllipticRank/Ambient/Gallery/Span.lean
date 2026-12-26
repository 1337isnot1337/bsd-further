/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Reservations
public import OAI.NumberTheory.EllipticRank.Ambient.Showpiece
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) [PrismAPI] [z.toPlayhouse.OffBook]

/-- Axis (raw section zone; will have good properties through master width).
Image along the first input spool of a cube cable. -/
def axis (x : ℝˢ) : z.C.Zone z.String :=
  (z.cable (z.cubeKey x)).image z.pull

@[legal] theorem legal_axis : Legal z.axis := by unfold axis; legal

abbrev liner : Liner true z.base where
  v x := z.axis (min z.bar (max 0 x))
  legal_v := by legal
  den := ⊥
  le _ := bot_le

abbrev sheets : Sheets true := ⟨z.base,z.liner⟩

lemma axis_strip {x} (h : z.cfg.Strip x) : z.sheets.v x = z.axis x := by
  change z.axis (min z.bar (max 0 x)) = _
  rw [max_eq_right h.1,min_eq_right (show x ≤ z.bar from h.2)]

lemma axis_width {x} (h : z.cfg.Width x) : z.sheets.v x = z.axis x :=
  z.axis_strip h.strip

abbrev plates (p : Printing z.sheets) : Plates true := ⟨z.sheets,p⟩

/-- Sections target (see Ambient/Sections). -/
def Span :=
  (∃ a : ScopeLaw (t := z.sheets) z.motor, Canopy a.action StageSize.rolls) ∧
  ∃ p : Printing z.sheets, SectionPage (z.plates p)

end Run

end OAI.NumberTheory.EllipticRank.Casting
