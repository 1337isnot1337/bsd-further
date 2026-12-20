/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Compare
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.BasicProof
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-! Interval calls agree between integral d test and delta, by clamping. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet C11EC Energy OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable
  {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
  {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)

local notation "D" => Deg.test (g.d A) (Beta.sq 1 (fun i ↦ x i))
local notation "δ" => g.delta A x

variable [DeltaQuad]

lemma deg_eq_delta {Z} (hz : (g.d A).Reg Z) :
    (D).deg Z = (δ).deg Z :=
  (Beta.sq_dot ..).trans (DeltaQuad.quad hz x)

lemma test_law [CodeFacts] : (D).Law := by
  let p := (1 : Beta).sq (fun i ↦ (x i : ℝ))
  exact (sectionBasic.main g A).law.map p.dot (map_zero _) (map_add _)
    (Form.monotone_dot (Beta.sq_nonneg _ _))

lemma interval_eq_delta [Clamp] [DeltaCalls] [CodeFacts]
    {X Y} (le : X ≤ Y) (hx : (D).Reg X) (hy : (D).Reg Y) :
    ((D).interval X Y).H = ((δ).interval X Y).H := by
  funext t
  have full := g.delta_fullOn A x
  have law := g.test_law A x
  have h := Clamp.limit law full (fun _ hz ↦ ⟨hz x,(deg_eq_delta g A x hz).symm⟩) le hx hy t
  have k := Clamp.limit_full full le (hx x) (hy x) t
  rw [Deg.score, deg_eq_delta g A x hx] at h
  refine add_right_cancel (tendsto_nhds_unique_of_eventuallyEq h k ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [Deg.penalizeSeg, Deg.penalizeSeg, Deg.H_shift, Deg.H_shift,
    DeltaCalls.calls g A x _ _ (by rintro (_ | _); exact hx; exact hy) (fun _ ↦ hr)]

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
