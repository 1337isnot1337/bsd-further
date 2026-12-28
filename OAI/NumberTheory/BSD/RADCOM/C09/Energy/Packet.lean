/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.ST.Z
import Mathlib.Tactic.Simps.Basic

@[expose] public section

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.C09

@[ext]
structure Wave where
  q : ℍ
  b : ℝ
  left : ℝ
  right : ℝ
  amp : 8 * ‖q‖ ≤ b
  len : left + 1 < right

initialize_simps_projections Wave (as_prefix q, as_prefix b, as_prefix left, as_prefix right)

namespace Wave

variable {G : QGroup} (w : Wave)

lemma left_lt_right : w.left < w.right := by linarith [w.len]

lemma b_nonneg : 0 ≤ w.b := (by positivity : 0 ≤ 8 * ‖w.q‖).trans w.amp

/-- Interval length. -/
def L : ℝ := w.right - w.left

lemma one_lt_L : 1 < w.L := by unfold L; linarith [w.len]

lemma L_pos : 0 < w.L := lt_trans zero_lt_one w.one_lt_L

def δ : ℝ := w.b / Real.sqrt w.L

lemma δ_nonneg : 0 ≤ w.δ := div_nonneg w.b_nonneg (Real.sqrt_nonneg _)

instance : Star Wave where
  star a := ⟨star a.q, a.b, -a.right, -a.left, by simpa using a.amp, by linarith [a.len]⟩

@[simp] lemma q_star : (star w).q = star w.q := rfl

@[simp] lemma b_star : (star w).b = w.b := rfl

@[simp] lemma left_star : (star w).left = -w.right := rfl

@[simp] lemma right_star : (star w).right = -w.left := rfl

@[simp] lemma L_star : (star w).L = w.L := by simp [L]; ring

@[simp] lemma δ_star : (star w).δ = w.δ := by simp [δ]

instance : InvolutiveStar Wave where
  star_involutive a := by apply Wave.ext <;> simp

def mass : ℝ := 2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2)) * w.b / w.L

def comass : ℝ := (star w).mass

@[simp] lemma mass_star : (star w).mass = w.comass := rfl

@[simp] lemma comass_star : (star w).comass = w.mass := by simp [comass]

lemma mass_nonneg : 0 ≤ w.mass := by
  have h := Real.exp_lt_exp.mpr
    (show -w.right/2 < -w.left/2 by linarith [w.left_lt_right])
  have := w.b_nonneg
  have := w.L_pos
  unfold mass
  positivity

lemma comass_nonneg : 0 ≤ w.comass := (star w).mass_nonneg

/-- Change the sign of the mixed entry. -/
@[simps q b left right]
def oppo : Wave := { w with q := -w.q, amp := by simpa only [norm_neg] using w.amp }

@[simp] lemma δ_oppo : (w.oppo).δ = w.δ := rfl

@[simp] lemma mass_oppo : (w.oppo).mass = w.mass := rfl

@[simp] lemma comass_oppo : (w.oppo).comass = w.comass := rfl

lemma star_oppo : star w.oppo = (star w).oppo := by apply Wave.ext <;> simp

/-- Scale the profile (negative inputs treated as zero). -/
@[simps q b left right]
def scale (c : ℝ) (u : Wave) : Wave := {
  u with
  q := (max 0 c) • u.q
  b := (max 0 c) * u.b
  amp := by
    rw [norm_smul, Real.norm_of_nonneg (le_max_left ..), mul_left_comm]
    exact mul_le_mul_of_nonneg_left u.amp (le_max_left ..)
}

section
variable (c : ℝ)

@[simp] lemma L_scale : (w.scale c).L = w.L := rfl

@[simp] lemma mass_scale : (w.scale c).mass = (max 0 c) * w.mass := by
  simp only [mass, left_scale, right_scale, b_scale, L_scale]; ring

end

/-- Right translate by `y`: profile at z is old profile at `z * y⁻¹`. -/
@[simps q b left right]
def rt (y : Z G) (u : Wave) : Wave where
  q := u.q * y.s
  b := Real.exp (y.t / 2) * u.b
  left := u.left + y.t
  right := u.right + y.t
  amp := by
    rw [norm_mul, Z.s, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, QGroup.norm_coe, mul_one,
      ← mul_assoc, mul_comm _ (Real.exp _)]
    exact mul_le_mul_of_nonneg_left u.amp (Real.exp_pos _).le
  len := by linarith [u.len]

section
variable (y : Z G)

@[simp] lemma L_rt : (w.rt y).L = w.L := by simp [L]

@[simp] lemma δ_rt : (w.rt y).δ = Real.exp (y.t/2) * w.δ := by simp [δ, mul_div_assoc]

lemma comass_eq :
    w.comass = 2 * (Real.exp (w.right/2) - Real.exp (w.left/2)) * w.b / w.L := by
  simp [comass, mass]

@[simp] lemma mass_rt : (w.rt y).mass = w.mass := by
  rw [mass, left_rt, right_rt, b_rt, L_rt, mass]
  congr 1
  rw [← mul_assoc, mul_assoc (2 : ℝ), sub_mul, ← Real.exp_add, ← Real.exp_add]
  ring_nf

@[simp] lemma comass_rt : (w.rt y).comass = y.R * w.comass := by
  rw [comass_eq, comass_eq, Z.R, left_rt, right_rt, b_rt, L_rt, add_div, add_div,
    Real.exp_add, Real.exp_add, show Real.exp y.t = Real.exp (y.t/2) * Real.exp (y.t/2) by
      rw [← Real.exp_add, add_halves]]
  ring
end

end Wave

/-- Formal finite sum of waves (NOT quotiented by same profile). -/
def Packet := Multiset Wave

instance : AddCommMonoid Packet := inferInstanceAs (AddCommMonoid (Multiset Wave))

/-- One-wave packet. -/
def Wave.packet (w : Wave) : Packet := ({w} : Multiset Wave)

namespace Packet

variable {G : QGroup} {M : Type*} [AddCommMonoid M]

@[elab_as_elim, induction_eliminator]
lemma induction {motive : Packet → Prop} (p : Packet)
    (zero : motive 0)
    (wave : ∀ w : Wave, motive w.packet)
    (add : ∀ p t : Packet, motive p → motive t → motive (p + t)) : motive p :=
  Multiset.induction_on (p := motive) p zero fun w s ih => by
    rw [← Multiset.singleton_add]
    exact add w.packet s (wave w) ih

/-- Sum a wave observable over a packet. -/
def fold (f : Wave → M) (p : Packet) : M := (Multiset.map f p).sum

/-- The additive map underlying the packet observables and transformations. -/
def lift (f : Wave → M) : Packet →+ M :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)

section
variable (f : Wave → M)

@[simp] lemma fold_zero : fold f 0 = 0 := map_zero (lift f)

@[simp] lemma fold_packet (w : Wave) : fold f w.packet = f w := by
  rw [fold, Wave.packet, Multiset.map_singleton, Multiset.sum_singleton]

private lemma lift_packet (w : Wave) : lift f w.packet = f w := fold_packet f w

@[simp] lemma fold_add (p t : Packet) : fold f (p+t) = fold f p + fold f t := map_add (lift f) p t

end

private lemma fold_nonneg {f : Wave → ℝ} (hf : ∀ w, 0 ≤ f w) (p : Packet) : 0 ≤ fold f p :=
  Multiset.sum_nonneg (Multiset.forall_mem_map_iff.mpr fun w _ => hf w)

instance : Star Packet where
  star := fold fun w => (star w).packet

@[simp] lemma star_packet (w : Wave) : star w.packet = (star w).packet := fold_packet _ _

instance : StarAddMonoid Packet where
  star_add p t := fold_add _ _ _
  star_involutive p := by
    have hz : star (0 : Packet) = 0 := fold_zero _
    have ha (p t : Packet) : star (p + t) = star p + star t := fold_add _ _ _
    induction p <;> simp [*]

def q : Packet →+ ℍ := lift (Wave.q)

@[simp] lemma q_packet (w : Wave) : w.packet.q = w.q := lift_packet _ _

lemma q_add (p t : Packet) : (p+t).q = p.q + t.q := map_add q p t

def b : Packet →+ ℝ := lift (Wave.b)

@[simp] lemma b_packet (w : Wave) : w.packet.b = w.b := lift_packet _ _

def δ : Packet →+ ℝ := lift (Wave.δ)

lemma δ_zero : δ 0 = 0 := map_zero δ

@[simp] lemma δ_packet (w : Wave) : w.packet.δ = w.δ := lift_packet _ _

lemma δ_add (p t : Packet) : (p+t).δ = p.δ + t.δ := map_add δ p t

def mass : Packet →+ ℝ := lift (Wave.mass)

lemma mass_zero : mass 0 = 0 := map_zero mass

@[simp] lemma mass_packet (w : Wave) : w.packet.mass = w.mass := lift_packet _ _

lemma mass_add (p t : Packet) : (p+t).mass = p.mass + t.mass := map_add mass p t

def comass : Packet →+ ℝ := lift (Wave.comass)

lemma comass_zero : comass 0 = 0 := map_zero comass

@[simp] lemma comass_packet (w : Wave) : w.packet.comass = w.comass := lift_packet _ _

lemma comass_add (p t : Packet) : (p+t).comass = p.comass + t.comass := map_add comass p t

@[simp] lemma q_star (p : Packet) : (star p).q = star p.q := by
  induction p <;> simp [*]

lemma b_nonneg (p : Packet) : 0 ≤ p.b := fold_nonneg Wave.b_nonneg p

lemma δ_nonneg (p : Packet) : 0 ≤ p.δ := fold_nonneg Wave.δ_nonneg p

@[simp] lemma δ_star (p : Packet) : (star p).δ = p.δ := by
  induction p <;> simp [*]

lemma mass_nonneg (p : Packet) : 0 ≤ p.mass := fold_nonneg Wave.mass_nonneg p

@[simp] lemma mass_star (p : Packet) : (star p).mass = p.comass := by
  induction p <;> simp [*]

lemma comass_nonneg (p : Packet) : 0 ≤ p.comass := fold_nonneg Wave.comass_nonneg p

@[simp] lemma comass_star (p : Packet) : (star p).comass = p.mass := by
  induction p <;> simp [*]

def oppo : Packet →+ Packet := lift (fun w => (w.oppo).packet)

@[simp] lemma oppo_packet (w : Wave) : w.packet.oppo = (w.oppo).packet := lift_packet _ _

def scale (c : ℝ) : Packet →+ Packet := lift (fun w => (w.scale c).packet)

@[simp] lemma scale_packet (c : ℝ) (w : Wave) : w.packet.scale c = (w.scale c).packet := lift_packet _ _

def rt (y : Z G) : Packet →+ Packet := lift (fun w => (w.rt y).packet)

@[simp] lemma rt_packet (y : Z G) (w : Wave) : w.packet.rt y = (w.rt y).packet := lift_packet _ _

section
variable (p : Packet)

@[simp] lemma q_oppo : (p.oppo).q = -p.q := by
  induction p <;> simp [*, add_comm]

@[simp] lemma b_oppo : (p.oppo).b = p.b := by
  induction p <;> simp [*]

@[simp] lemma δ_oppo : (p.oppo).δ = p.δ := by
  induction p <;> simp [*]

@[simp] lemma mass_oppo : (p.oppo).mass = p.mass := by
  induction p <;> simp [*]

@[simp] lemma comass_oppo : (p.oppo).comass = p.comass := by
  induction p <;> simp [*]

end

section
variable (p : Packet) (c : ℝ)

@[simp] lemma b_scale : (p.scale c).b = (max 0 c) * p.b := by
  induction p <;> simp [*, mul_add]

end

section
variable (p : Packet) (y : Z G)

@[simp] lemma q_rt : (p.rt y).q = p.q * y.s := by
  induction p <;> simp [*, add_mul]

@[simp] lemma δ_rt : (p.rt y).δ = Real.exp (y.t/2) * p.δ := by
  induction p <;> simp [*, mul_add]

@[simp] lemma mass_rt : (p.rt y).mass = p.mass := by
  induction p <;> simp [*]

@[simp] lemma comass_rt : (p.rt y).comass = y.R * p.comass := by
  induction p <;> simp [*, mul_add]

end

lemma star_oppo (p : Packet) : star p.oppo = (star p).oppo := by
  induction p <;> simp [Wave.star_oppo, *]

end Packet
end OAI.NumberTheory.BSD.RADCOM.C09
