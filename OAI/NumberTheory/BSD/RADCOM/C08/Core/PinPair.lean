/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.AtlasAPI
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

/-!
# High and low kernel pins

At a germ, either family is an antitone family converting sup to inf,
with the same lengths; fusion from a pair of profiles means that the
shortened intersection lies under both pins of the target profile.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel
open Sheet OAI.NumberTheory.HeckeWeil.AR Rotor Rotor.Atlas Filter

variable {W : Coh} {G : QGroup} (T : Kernel W G) {R : Rotor W G}

/-- Sequence for low pin. -/
def sweep (g : R.rotation.Germ) (P : Profile G) : ℝ → W.G.Cut := fun n =>
  T.ker (P.rt (g.z⁻¹ * Z.tau (-n)))

lemma sweep_rt (g : R.rotation.Germ) (P : Profile G) :
    T.sweep g (P.rt g.z) = fun n => T.ker (P.rt (Z.tau (-n))) := by
  funext n
  rw [sweep, Profile.rt_rt, mul_inv_cancel_left]

lemma fusion_iff_relay (g : R.rotation.Germ) (P Q D : Profile G) (L b : ℝ) :
    T.Fusion R g P Q D L b ↔
      R.Relay g L b T.obj (fun _ => T.ker P) (T.sweep g Q) (fun _ => T.ker D) (T.sweep g D) :=
  .rfl

section
variable [R.Atlas]

/-- High pin of profile. -/
def high (g : R.rotation.Germ) (b : ℝ) (P : Profile G) : Lat g b T.obj :=
  pin g b T.obj (fun _ => T.ker P)

/-- Low pin of profile. -/
def low (g : R.rotation.Germ) (b : ℝ) (P : Profile G) : Lat g b T.obj := pin g b T.obj (T.sweep g P)

end

namespace Input

variable {T} (h : T.Input R) (g : R.rotation.Germ)
include h

lemma visible_sweep (P : Profile G) : W.VisibleSeq T.obj (T.sweep g P) :=
  fun _ => h.visible _

lemma cheap_sweep (P : Profile G) : W.Cheap T.obj atTop (T.sweep g P) := by
  unfold sweep
  simp only [← Profile.rt_rt]
  exact h.cheap _

lemma ulen_sweep (P : Profile G) :
    ulen g.U (T.sweep g P) = len (T.ker P) := by
  simp only [ulen, sweep, h.len_ker, Profile.mass_rt]
  exact tendsto_const_nhds.limUnder_eq

variable [R.Atlas] {b L : ℝ} (hb : 0 < b)
include hb

lemma len_low (P : Profile G) : len (T.low g b P) = b * len (T.ker P) := by
  rw [low, len_pin g hb (h.visible_sweep g P), h.ulen_sweep]

lemma high_zero : T.high g b 0 = ⊤ := by
  rw [high, h.ker_zero, pin_full g hb h.neutral.bundle]

lemma low_zero : T.low g b 0 = ⊤ := by
  unfold low sweep
  simp only [Profile.rt_zero, h.ker_zero]
  exact pin_full g hb h.neutral.bundle

lemma high_anti : Antitone (T.high g b) :=
  fun _ _ e => pin_mono g hb (h.visible _).seq (h.visible _).seq (fun _ => h.ker_anti e)

lemma low_anti : Antitone (T.low g b) :=
  fun _ _ e => pin_mono g hb (h.visible_sweep g _) (h.visible_sweep g _)
    (fun _ => h.ker_anti (Profile.rt_mono e _))

lemma fusion_iff (hl : b ≤ L) {P Q D : Profile G} :
    T.Fusion R g P Q D L b ↔
      shorter b (T.high g L P ⊓ T.low g L Q) ≤ T.high g b D ⊓ T.low g b D :=
  (T.fusion_iff_relay ..).trans
    (relay_iff g hb hl (h.visible _).seq (h.visible_sweep g _)
      (h.visible _).seq (h.visible_sweep g _))

variable [R.Audit]

lemma high_sup (P Q : Profile G) :
    T.high g b (P ⊔ Q) = T.high g b P ⊓ T.high g b Q := by
  unfold high
  rw [h.ker_sup, pin_const_inf g hb (h.visible _) (h.visible _)]

lemma low_sup (P Q : Profile G) :
    T.low g b (P ⊔ Q) = T.low g b P ⊓ T.low g b Q := by
  have e : T.sweep g (P ⊔ Q) = T.sweep g P ⊓ T.sweep g Q := by
    funext n
    rw [sweep, Profile.rt_sup, h.ker_sup]
    rfl
  rw [low, e]
  have p := h.visible_sweep g P
  have q := h.visible_sweep g Q
  exact pin_inf g hb p q
    (disc_cheap g hb p q h.neutral (h.cheap_sweep ..) (h.cheap_sweep ..))

lemma gap_high (P Q : Profile G) :
    gap (T.high g b P) (T.high g b Q) = b * gap (T.ker P) (T.ker Q) :=
  gap_pin_const g hb (h.visible _) (h.visible _)

lemma gap_low (P Q : Profile G) :
    gap (T.low g b P) (T.low g b Q) = b * gap (T.ker P) (T.ker Q) := by
  rw [gap_eq, ← h.low_sup g hb, h.len_low g hb, h.len_low g hb, h.ker_sup,
    ← mul_sub, ← gap_eq]

omit [R.Audit] in
private lemma continuous_of_gap {f : Profile G → Lat g b T.obj}
    (he : ∀ P Q, gap (f P) (f Q) = b * gap (T.ker P) (T.ker Q)) :
    Continuous f := by
  apply LipschitzWith.continuous (K := ⟨b * T.ρ, mul_nonneg hb.le h.ρ_pos.le⟩)
  refine .of_dist_le_mul fun P Q => ?_
  rw [dist_eq_d1, d1_eq, he, he, ← mul_add]
  change b * dist (T.ker P) (T.ker Q) ≤ b * T.ρ * dist P Q
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.dist_ker_le ..) hb.le

lemma continuous_high : Continuous (T.high g b) :=
  continuous_of_gap h g hb (h.gap_high g hb)

lemma continuous_low : Continuous (T.low g b) :=
  continuous_of_gap h g hb (h.gap_low g hb)

end Input
end OAI.NumberTheory.BSD.RADCOM.Kernel
