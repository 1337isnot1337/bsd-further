/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.TensorRate.Patch
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound
import OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs
import OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLawProofs

public section

theorem OAI.NumberTheory.Transcendence.TensorRate.FlatLaw.holds :
    OAI.NumberTheory.Transcendence.TensorRate.FlatLaw :=
  @OAI.NumberTheory.Transcendence.TensorRate.FlatLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.JointConvexity.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw.holds)
