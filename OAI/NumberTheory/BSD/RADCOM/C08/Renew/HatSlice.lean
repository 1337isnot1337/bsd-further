/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Proof

/-!
# Hat slices of ready phase RFs

`PhaseRF.Ready`: at test-profile and box slots apply the general facts on
induced slices, with shifted widths. Slice arrows on slot exits are epic.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Coh Renew
variable {W : Coh} {G : QGroup} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {F : PhaseRF W S G} {R : Rotation (W.evalBase S) G} {B : Box} {P : Profile G}

namespace PhaseRF.Ready
variable {s : W.C.Slice} (h : F.Ready R) (c : Coded R.rotor.action s)
include h c

theorem hatted (hp : F.Mark B P) (w : ℝ) :
    Hatted (F.PS B P w) (F.hat R B P w) s (F.hatSlice R s B P w) :=
  (h.hats.indu hp w).hatted c

theorem r_hat (hp : F.Mark B P) (w : ℝ) :
    W.r (F.hatSlice R s B P w).obj = W.r s.obj * (F.fam.ρ * P.mass) := by
  rw [(h.hats.indu hp w).r c (h.hatted c hp w), h.rank_PS hp]

theorem d_hat (hp : F.Mark B P) (w b : ℝ) :
    W.d (F.hatSlice R s B P (w+b)).obj = W.r s.obj * W.d (F.PS B P w) +
      (W.d s.obj + b * W.r s.obj) * (F.fam.ρ * P.comass) := by
  rw [(h.hats.indu hp _).d c (h.hatted c hp _), h.d_PS hp]
  ring

omit c in
theorem indu_box (B w) :
    Induces R.rotor.action (F.fam.S B w) F.fam.ρ B.profile (F.boxHat R B w) := by
  rw [← h.ps.PS_box]; exact h.hats.indu (h.mark_box B) w

theorem box_hatted (B w) :
    Hatted (F.fam.S B w) (F.boxHat R B w) s (F.boxSlice R s B w) :=
  (h.indu_box ..).hatted c

private theorem exit_hi (hp : F.Mark B P) (w : ℝ) :
    (F.prExit B P w * s.host.id).map (F.boxSlice R s B w).hi = (F.hatSlice R s B P w).hi := by
  rw [(h.box_hatted c ..).hi_eq, (h.hatted c hp ..).hi_eq]
  exact h.hats.exit hp w c.hi

theorem over_hatExit (hp : F.Mark B P) (w : ℝ) :
    (F.boxSlice R s B w).Over (F.hatSlice R s B P w) (F.prExit B P w * s.host.id)
      (F.hatExit R s B P w) := by
  apply Slice.Span.over
  have x := h.box_hatted c B w
  have y := h.hatted c hp w
  refine ⟨x.sat.valid, y.sat.valid, ?_, ?_, (h.exit_hi c hp w).le⟩
  · rw [x.host, y.host]
    exact (F.prExit_on ..).mul (by wt)
  · rw [x.lo_eq, y.lo_eq]
    exact (h.hats.exit hp w c.lo).le

theorem epi_hatExit (hp : F.Mark B P) (w : ℝ) :
    (F.hatExit R s B P w).Epi := by
  rw [(h.over_hatExit c hp w).epi_iff, h.exit_hi c hp]
  exact le_sup_left

end PhaseRF.Ready

namespace Renew.LineInput
open Filter Topology

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
    {D : Coh} {L : Ultra U (fun _ => W) D} [L.BundleLaws]
    {c : ι → ℝ} {s n : ι → W.C.Slice} {j : L.BLink} {t : ℝ}

theorem tendsto_d_hat (h : LineInput R.rotor.action c s n j t)
    (r : F.Ready R) (hp : F.Mark B P) (w : ℝ) :
    Tendsto (fun i => W.d (F.hatSlice R (s i) B P (w + (c i - t))).obj) U
      (𝓝 (W.d (F.PS B P w))) := by
  have l := (h.tendsto_r.mul_const (W.d (F.PS B P w))).add
    (h.tendsto_d.mul_const (F.fam.ρ * P.comass))
  rw [one_mul, zero_mul, add_zero] at l
  exact l.congr' (h.code.mono fun _ hi => (r.d_hat hi hp ..).symm)

end Renew.LineInput
end OAI.NumberTheory.BSD.RADCOM
