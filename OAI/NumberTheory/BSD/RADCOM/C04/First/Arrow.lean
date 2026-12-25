/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Pull
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Window
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI

/-!
# Integral arrows

On first tapes, we don't ask for a full category. It suffices to have action on
generic and local cuts for the particular arrows at hand, with an enhanced
determinant inequality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

universe u v
variable {ι : Type v} {ν : ι → ℝ}
variable (A : Arith.{u} ν)

/-- Nonnegative extended cost on cuts. -/
def _root_.OAI.NumberTheory.HeckeWeil.AR.Arith.eht (x : A.L) : ℝ≥0∞ :=
  WithTop.map Real.toNNReal (A.ht x)

/-- Specialization into rank-lattice windows. -/
def _root_.OAI.NumberTheory.HeckeWeil.AR.Arith.red [AngleAPI.{u, v}] (i : ι) (t : ℝ) (x : A.L)
    : Win (A.Y i) t := ⟨
  A.spec i x t,
  by
    obtain h | h := le_total 0 t
    · rw [max_eq_left h]
      exact (A.isSpec i).cap x h
    · rw [max_eq_right h, (A.isSpec i).nonpos x h]
      simp [InCap]
⟩

/-- Integral arrow, oriented in the direction cuts are sent. -/
structure Arrow (B : Arith.{u} ν) extends Paid A.eht B.eht where
  loc (i : ι) (t : ℝ) : Pull (Win (A.Y i) t) (Win (B.Y i) t)
  loc_widen (i) {s t} (h : s ≤ t) (x)
    : (loc i t).map (Win.widen h x) = Win.widen h ((loc i s).map x)
  loc_red [AngleAPI.{u, v}] (i t x) : (loc i t).map (A.red i t x) ≤ B.red i t (map x)
  det [AngleAPI.{u, v}] (x y) (V : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ V, 0 ≤ t i)
    : A.eht (x ⊓ comap y) + B.eht (map x ⊔ y)
        + ENNReal.ofReal
          (∑ i ∈ V, ν i *
            (t i * gap (map x) y -
              gap ((loc i (t i)).map (A.red i (t i) x)) (B.red i (t i) y)))
      ≤ A.eht x + B.eht y

end OAI.NumberTheory.BSD.RADCOM.First
