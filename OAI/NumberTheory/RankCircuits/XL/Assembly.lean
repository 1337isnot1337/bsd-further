/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Flare
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Helm
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Inflame
public import OAI.NumberTheory.RankCircuits.XL.Auto.Bridge
public import OAI.NumberTheory.RankCircuits.XL.Auto.Ihara
public import OAI.NumberTheory.RankCircuits.XL.Classic.Dream
public import OAI.NumberTheory.RankCircuits.XL.Classic.Finale
public import OAI.NumberTheory.RankCircuits.XL.Cross.CofreeProof
public import OAI.NumberTheory.RankCircuits.XL.Cross.FanProof
public import OAI.NumberTheory.RankCircuits.XL.DL.Tempest
public import OAI.NumberTheory.RankCircuits.XL.EC.Endgame
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Detection
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Away
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Coil
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Spec
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Needle
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Canyons
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Falls
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Rifts
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Backwash
public import OAI.NumberTheory.RankCircuits.XL.GK.Exposure
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Fork
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pale
public import OAI.NumberTheory.RankCircuits.XL.Gal.Woven
public import OAI.NumberTheory.RankCircuits.XL.Iw.BeamProof
public import OAI.NumberTheory.RankCircuits.XL.Iw.GearProof
public import OAI.NumberTheory.RankCircuits.XL.Modularity
public import OAI.NumberTheory.RankCircuits.XL.Patch.Gate
public import OAI.NumberTheory.RankCircuits.XL.Pit.Chart
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Library
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Proof
public import OAI.NumberTheory.RankCircuits.XL.Reef.GeometryProof
public import OAI.NumberTheory.RankCircuits.XL.Reef.JettyProof
public import OAI.NumberTheory.RankCircuits.XL.Reef.LedgeProof
public import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
public import OAI.NumberTheory.RankCircuits.XL.Silk.ReesSpin
public import OAI.NumberTheory.RankCircuits.XL.Sys.Clapper
public import OAI.NumberTheory.RankCircuits.XL.Sys.Landfall
public import OAI.NumberTheory.RankCircuits.XL.Sys.Rain

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

variable [FiberAPI] [MicAPI X]

variable {p : Primes} (pq : p ≠ q)
include pq

lemma wild_cart (w : V p) (h : Glacier.Held q (ball q 1) w)
    (τ) (b : τ ∈ wild q) :
    Glacier.bow q τ (wild_le_inertia q b) • w - w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  have i := wild_le_inertia q b
  rw [← croon_cv i]
  exact (ripe.wild_cover (o.cool pq) (croon_verse i) b (m.up l)).cartier o ((r.smul _).sub r)

lemma rotor_cart (w : V p) (h : Glacier.Held q (ball q 1) w) :
    ∑ i ∈ Finset.range (q.val+1),
      Glacier.tie q (tau q) (tau_mem q) (rotor q) (det_rotor q) ^ i • w ∈ cart p q := by
  obtain ⟨_,o,_,r,_,e,m⟩ := Page.depth_one pq h
  obtain ⟨_,l,_,ripe⟩ := Page.to_ripe e
  obtain ⟨P,t,c⟩ := Verse.make (tau_mem q) (det_rotor q)
  rw [← c]
  exact (ripe.rotor_cover (o.cool pq) t (m.up l)).cartier o
    (rep_sum _ _ _ (fun _ _ => by rw [← map_pow]; exact r.smul _))

theorem shelf : Glacier.Shelf q (asleep p q) (cart p q) (toll q) where
  pos := toll_pos q
  anchor := Cart.anchored p q
  residue := Asleep.residue
  r_upper := Asleep.upper
  r_inertia := Asleep.inert
  r_froben := Asleep.froben
  graph := detection pq
  plain := plain_cart pq
  lift := lift_mast pq
  differences _ h a b away _ := differences h a b away
  wild := wild_cart pq
  torus := ⟨rotor q,det_rotor q,order_rotor q,rotor_cart pq⟩

omit pq

theorem geometry : Geometry where
  holds _ _ h := ⟨_,_,_,shelf h⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end

/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)
variable {x : M}

/-! Special (new exponent one): quadratic relation and Mazur kernel. -/

lemma detect_iw (hx : Stable q (flag q 1) x) (hj : x ∈ a.J) (e : a.d x = 0) : x = 0 := by
  apply a.d_detect x hj
  intro k
  rw [← hereG_kin]
  exact (a.arc hj).iw (sample_flag _ hx) (by rw [sample_one, e]) k

variable [SMulCommClass GA GQ M]

lemma special (h : New q 1 x) (hj : x ∈ a.J) :
    loc q (frob q) • x - q.val • Up q x = 0 := by
  rw [h.up_one, smul_neg, sub_neg_eq_add]
  apply a.detect_iw ((h.stable.smul _).add (h.W.stable.smul _))
    (a.J.add_mem (a.j_loc hj _) (a.J.nsmul_mem (a.j_shift hj _) _))
  rw [map_add, map_nsmul, a.d_f h.stable hj, neg_add_cancel]

lemma special_of_missing (m : ℕ)
    (hx : x ∈ Alt q M) (h : New q 1 x) (e : m • a.r x = 0) :
    (q.val * m) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  have hj : (q.val * m) • x ∈ a.J := by
    rw [mul_smul]
    exact a.modal (a.C.nsmul_mem (a.differences hx) _)
      (sample_iw_vanish (h.smul _) (by rw [map_nsmul, e]) (a.r_fixed _))
  rw [smul_sub, ← smul_comm (loc q _), smul_comm (q.val * _) q.val, ← Up_smul]
  exact a.special (h.smul _) hj

lemma mazur (hx : x ∈ Alt q M) (h : New q 1 x) (z : a.lower x = 0) :
    (q.val * a.b) • (loc q (frob q) • x - q.val • Up q x) = 0 := by
  apply a.special_of_missing a.b hx h
  rw [← a.match_lower _ ⟨hx, h.stable⟩, z, map_zero]

lemma quadratic (hx : x ∈ Alt q M) (h : New q 1 x) :
    let y := loc q (frob q) • x - Up q x
    (q.val * a.b) • (loc q (frob q) • y - q.val • Up q y) = 0 := by
  dsimp only
  apply a.special_of_missing
  · rw [h.up_one, sub_neg_eq_add]
    exact (Alt q M).add_mem (Alt.localGal hx _) (Alt.shift hx _)
  · rw [h.up_one, sub_neg_eq_add]
    exact (h.smul _).add h.W
  · rw [map_sub, a.r_up h.stable, sub_self, smul_zero]
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end

/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

namespace Model
open Auto.GL2

variable {q : Primes} {M : Type} [AddCommGroup M] [DistribMulAction GA M]
  [DistribMulAction GQ M]
variable (a : Model q M)

variable [SMulCommClass GA GQ M]

include a in
/-- All local tests, with combined tolerance. -/
theorem limits : ∃ b, Case q M b := by
  let b := (q.val * a.b) * (slip q ^ 2 * crack q)
  have qm : q.val * a.b ∣ b := dvd_mul_right _ _
  have m : a.b ∣ b := (dvd_mul_left _ _).trans qm
  have deep : slip q ^ 2 ∣ b := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have tame : crack q ∣ b := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact ⟨b, {
    pos := Nat.mul_pos (Nat.mul_pos q.property.pos a.pos)
      (Nat.mul_pos (pow_pos (slip_pos q) _) (crack_pos q))
    unram _ ht _ hx := annihilate m (a.unram ht hx)
    es _ hx := annihilate m (a.es hx)
    high _ hn _ hx h := annihilate deep (a.high hn hx h)
    quadratic _ hx h := annihilate qm (a.quadratic hx h)
    mazur := ⟨a.lower, a.runoff, fun _ hx h e => annihilate qm (a.mazur hx h e)⟩
    wild _ ht _ hx := a.wild_bound ht hx
    dl := ⟨a.band, a.band_order, fun _ hx h => annihilate tame (a.dl hx h)⟩
  }⟩
end Model
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end

/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Glacier

variable [Analytic.Globe]

lemma Glacier.sound (p : Primes) : Sound (Analytic.V p) where
  gal := Analytic.sect_action
  rat a γ hg hb w := by
    have h : a = Duo.rat cyclHat γ := Duo.ext hg hb
    rw [h, Analytic.rat_smul]
  center := Analytic.scalar_V

/-- The local geometry tests from the connected geometry and Globe API. -/
theorem spec [Geometry] : Spec where
  holds p q ne := by
    obtain ⟨_, _, _, h⟩ := Geometry.holds p q ne
    obtain ⟨m⟩ := h.model (Glacier.sound p)
    exact m.limits
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end

public section
namespace OAI.NumberTheory.RankCircuits.XL.Assembly

-- Symbol and classical foundations
scoped instance : Auto.Germs := Auto.germs
scoped instance : Auto.Ihara := Auto.ihara
scoped instance : Auto.Width := Auto.width
scoped instance : Auto.Cofree := Cross.cofree
scoped instance : Iw.Beam := Iw.beam
scoped instance : Cross.Fan := Cross.fan
scoped instance : Analytic.Lantern := Quasi.lantern
scoped instance : Quasi.Criterion := Quasi.criterion
scoped instance : Classic.Reverie := Classic.reverie

-- Geometry
scoped instance : OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted := Quasi.weighted
scoped instance : Analytic.Generic := Analytic.generic
scoped instance : Analytic.FiberAPI := Analytic.fiberAPI
scoped instance : Analytic.Sparks := Analytic.sparks
scoped instance : GK.Envelope := GK.envelope
scoped instance (F : Type*) [Field F] : Silk.MicAPI F := Silk.micAPI F
scoped instance : Fiber.Geometry := Fiber.geometry
scoped instance : Fiber.Spec := Fiber.spec

-- Arithmetic
scoped instance : Seed.Ells := Seed.swoop.1
scoped instance : Seed.Scout := Seed.swoop.2.1
scoped instance : North.Chebot := Seed.swoop.2.2
scoped instance : Sys.Bell := Sys.bell
scoped instance : Gal.AtP := Pit.atP
scoped instance : Gal.Inertia := Gal.Lode.inertia_law
scoped instance : Gal.Twist := Gal.Lode.twist_law

-- Compatibility
scoped instance : Sys.Sea := Sys.rain
scoped instance : Sys.Current := Sys.water
scoped instance : Sys.TyphoonLaw := DL.typhoonLaw
scoped instance : Sys.Euler := DL.euler
scoped instance : Classic.Concert := Classic.Music.concert
scoped instance : Reef.Geometry := Reef.geometry
scoped instance : Reef.Ledge := Reef.ledge
scoped instance : Reef.Jetty := Reef.jetty

-- Patching
scoped instance : Iw.Gear := Iw.gear
scoped instance [Gal.TW] : Gal.Loom := Gal.loom
scoped instance [Gal.TW] : Patch.Standard := Patch.standard
scoped instance [Gal.TW] : Sys.Jump := Sys.jump

theorem combine [Gal.TW] [EC.Spinnaker] [Seed.Octagon] : Modularity :=
  fun E _ => EC.modular E

end OAI.NumberTheory.RankCircuits.XL.Assembly
