/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sight
public import OAI.NumberTheory.RankCircuits.XL.Pit.Bands
public import OAI.NumberTheory.RankCircuits.XL.Pit.Face

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

/-- The Teichmüller lift under the identification of Witt vectors over `F p` with `ℤ_[p]`. -/
@[no_expose]
def teich (p : Nat.Primes) : F p →* ℤ_[p] :=
  (WittVector.equiv p).toRingHom.toMonoidHom.comp (WittVector.teichmuller p)

lemma red_teich (a : F p) : 𝔯 p (teich p a) = a := by
  -- The constant coefficient is a ring map to the prime field, hence reduction modulo p.
  let e := WittVector.equiv p
  let f : ℤ_[p] →+* F p := WittVector.constantCoeff.comp e.symm.toRingHom
  have h := Sight.map_padic_smul f.toAddMonoidHom (teich p a) 1
  change f (teich p a * 1) = 𝔯 p (teich p a) * f 1 at h
  rw [mul_one, map_one, mul_one] at h
  rw [← h]
  change WittVector.constantCoeff (e.symm (e (WittVector.teichmuller p a))) = a
  rw [e.symm_apply_apply]
  exact WittVector.teichmuller_coeff_zero p a

def rev {M : Type} [CommMonoid M] (r : G p →* M) : G p →* M where
  toFun g := r g⁻¹
  map_one' := by rw [inv_one, map_one]
  map_mul' _ _ := by rw [mul_inv_rev, map_mul, mul_comm]

lemma char_cancel {M : Type} [CommMonoid M] (r : G p →* M) (g) : r g * r g⁻¹ = 1 := by
  rw [← map_mul,mul_inv_cancel,map_one]

lemma rev_cont {M : Type} [CommMonoid M] [TopologicalSpace M]
    {r : G p →* M} (h : Continuous r) : Continuous (rev r) := h.comp continuous_inv

def tiltChar (p : Nat.Primes) : G p →* ℤ_[p] := (rev (χ p) * (teich p).comp (ω p)) ^ 2

lemma tiltChar_val (g : G p) :
    tiltChar p g = (χ p g⁻¹ * teich p (ω p g))^2 := by
  rw [tiltChar,MonoidHom.pow_apply]
  rfl

lemma tiltChar_red (g : G p) : 𝔯 p (tiltChar p g) = 1 := by
  rw [tiltChar_val,map_pow,map_mul,red_teich]
  change (ω p g⁻¹ * ω p g)^2 = 1
  rw [mul_comm,char_cancel,one_pow]

lemma tiltChar_cont (p : Nat.Primes) : Continuous (tiltChar p) := by
  rw [show ⇑(tiltChar p) = _ from funext tiltChar_val]
  exact ((rev_cont (χ_cont p)).mul
    ((continuous_of_discreteTopology (f := teich p)).comp (ω_cont p))).pow _

private lemma tiltDiv (g : G p) : 𝔭 p ∣ tiltChar p g - 1 :=
  red_dvd (by rw [map_sub,tiltChar_red,map_one,sub_self])

@[no_expose]
def bias (p : Nat.Primes) (g : G p) : ℤ_[p] := (tiltDiv g).choose

lemma tilt_eq (g : G p) : tiltChar p g = 1 + 𝔭 p * bias p g := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact (tiltDiv g).choose_spec

lemma p_nonzero (p : Nat.Primes) : 𝔭 p ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero

lemma bias_cont (p : Nat.Primes) : Continuous (bias p) := by
  let f (x : ℤ_[p]) := 1 + 𝔭 p*x
  have cf : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have inj : Injective f := fun _ _ e =>
    mul_left_cancel₀ (p_nonzero p) (add_left_cancel e)
  apply (cf.isClosedEmbedding inj).isInducing.continuous_iff.mpr
  exact (tiltChar_cont p).congr tilt_eq

lemma bias_mul (g h : G p) :
    bias p (g*h) = bias p g + bias p h + 𝔭 p * bias p g * bias p h := by
  apply mul_left_cancel₀ (p_nonzero p)
  apply add_left_cancel (a := 1)
  rw [← tilt_eq,map_mul,tilt_eq,tilt_eq]
  ring

def biasLine (p : Nat.Primes) := fun g => 𝔯 p (bias p g)

lemma bias_wave (hp : 2 < (p : ℕ)) : Wave (biasLine p) := by
  refine ⟨Tip.horizontal (continuous_toZMod.comp (bias_cont p)) (fun g h => ?_),?_⟩
  · unfold biasLine
    rw [bias_mul,map_add,map_add,map_mul,map_mul,red_p,zero_mul,zero_mul,add_zero]
  let t := teich p (2: F p)⁻¹
  let a := 1 + 𝔭 p * t
  have ra : 𝔯 p a = 1 := by unfold a; rw [map_add,map_one,map_mul,red_p,zero_mul,add_zero]
  have ua : IsUnit a := padic_unit_iff.mpr (ra.trans_ne one_ne_zero)
  obtain ⟨g,hg,eg⟩ := cycl_onto_inertia p ua.unit
  have cg : χ p g = a := (congrArg Units.val eg).trans ua.unit_spec
  have og : ω p g = 1 := (congrArg (𝔯 p) cg).trans ra
  refine ⟨g⁻¹, (inertia p).inv_mem hg, ?_⟩
  have e : bias p g⁻¹ = 2*t + 𝔭 p * t^2 := by
    apply mul_left_cancel₀ (p_nonzero p)
    apply add_left_cancel (a := 1)
    rw [← tilt_eq,tiltChar_val,inv_inv,cg,char_inv,og,inv_one,map_one,mul_one]
    unfold a
    ring
  rw [biasLine,e,map_add,map_mul,map_ofNat,red_teich,map_mul,red_p,zero_mul,add_zero,
    mul_inv_cancel₀ (two_ne hp)]

end OAI.NumberTheory.RankCircuits.XL.Pit
