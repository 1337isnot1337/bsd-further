/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Divisibility.Prod

/-!
# The profinite integers

Reduction to all finite quotients by CRT.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)

/-- The profinite integers as a product. -/
abbrev ZHat := ∀ p : Primes, ℤ_[p]

/-- Units in the profinite integers, as a product. -/
abbrev UnitHat := ∀ p : Primes, ℤ_[p]ˣ

namespace ZHat

lemma exists_res (N : ℕ) (h : N ≠ 0) :
    ∃ f : ZHat →+* ZMod N, Continuous f := by
  let q (p : N.primeFactors) : Primes := ⟨p, Nat.prime_of_mem_primeFactors p.2⟩
  let part (p : N.primeFactors) : ZHat →+* ZMod ((p : ℕ) ^ N.factorization p) :=
    (residue (q p) (N.factorization p)).comp (Pi.evalRingHom _ (q p))
  have (p : N.primeFactors) : NeZero (p : ℕ) := ⟨(q p).property.ne_zero⟩
  let e := (ZMod.equivPi N h).symm.toRingHom
  have hc : Continuous (RingHom.pi part) := continuous_pi fun p =>
    (continuous_residue (q p) _).comp (continuous_apply (q p))
  exact ⟨e.comp (RingHom.pi part), (continuous_of_discreteTopology (f := e)).comp hc⟩

variable (N : ℕ) [NeZero N]

/-- Residue modulo N. -/
def res : ZHat →+* ZMod N := (exists_res N (NeZero.ne N)).choose

lemma continuous_res : Continuous (res N) :=
  (exists_res N (NeZero.ne N)).choose_spec

lemma prime_power_unique (p : Primes) (n : ℕ)
    (f : ZHat →+* ZMod (p.val ^ n)) (x : ZHat) :
    f x = residue p n (x p) := by
  let a := (residue p n (x p)).val
  have d : ((p.val ^ n : ℕ) : ZHat) ∣ x - (a : ZHat) := by
    refine pi_dvd_iff.mpr fun q => ?_
    simp only [Pi.sub_apply, Pi.natCast_apply, Nat.cast_pow]
    rcases eq_or_ne q p with rfl|h
    · exact (residue_eq_iff _ _ _ _).mp (by simp [a])
    exact ((padic_isUnit_prime h).pow n).dvd
  simpa only [map_natCast, map_sub, ZMod.natCast_self, zero_dvd_iff, a,
    ZMod.natCast_zmod_val, sub_eq_zero] using map_dvd f d

lemma res_prime_power (p : Primes) (n : ℕ) (x : ZHat) :
    res (p.val ^ n) x = residue p n (x p) :=
  prime_power_unique p n _ _

/-- Prime power component. -/
def cut (p : Primes) : ZMod N →+* ZMod (p.val ^ N.factorization p.val) :=
  ZMod.castHom (Nat.ordProj_dvd N p.val) _

omit [NeZero N] in
lemma cut_hom (f : ZHat →+* ZMod N) (p : Primes) (x : ZHat) :
    cut N p (f x) = residue p _ (x p) :=
  prime_power_unique p _ ((cut N p).comp f) _

@[simp] lemma cut_res (p : Primes) (x : ZHat) :
    cut N p (res N x) = residue p _ (x p) := cut_hom N _ p x

lemma cut_ext {x y : ZMod N} (h : ∀ p : Primes, cut N p x = cut N p y) : x = y := by
  apply (ZMod.equivPi N (NeZero.ne N)).injective
  funext p
  let q : Primes := ⟨p, Nat.prime_of_mem_primeFactors p.2⟩
  let π := (Pi.evalRingHom _ p).comp (ZMod.equivPi N (NeZero.ne N)).toRingHom
  change π x = π y
  rw [Subsingleton.elim π (cut N q)]
  exact h q

lemma res_unique (f : ZHat →+* ZMod N) (x : ZHat) :
    f x = res N x := by
  apply cut_ext
  intro p
  rw [cut_hom, cut_res]

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (x : ZHat) :
    ZMod.castHom h (ZMod M) (res N x) = res M x :=
  res_unique M ((ZMod.castHom h _).comp (res N)) _

lemma res_prime (p : Primes) (x : ZHat) :
    res p.val x = PadicInt.toZMod (x p) :=
  (res_unique _ (PadicInt.toZMod.comp (Pi.evalRingHom _ p)) _).symm

lemma res_eq_iff (x y : ZHat) :
    res N x = res N y ↔ ∀ p : Primes,
      residue p (N.factorization p.val) (x p) = residue p (N.factorization p.val) (y p) := by
  simp_rw [← cut_res]
  exact ⟨fun h => by rw [h]; exact fun _ => rfl, cut_ext N⟩

lemma ext_res {x y : ZHat} (h : ∀ (N : ℕ) [NeZero N], res N x = res N y) :
    x = y := by
  funext p
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact (res_prime_power p n x).symm.trans ((h _).trans (res_prime_power p n y))

end ZHat

namespace UnitHat

/-- Underlying profinite integer. -/
def val : UnitHat →* ZHat where
  toFun u := fun p => u p
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma val_apply (u : UnitHat) (p : Primes) : val u p = u p := rfl

lemma val_injective : Function.Injective val :=
  fun _ _ h => funext fun p => Units.ext (congrFun h p)

lemma continuous_val : Continuous val :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_apply p)

variable (N : ℕ) [NeZero N]

/-- Reduction mod N. -/
def res : UnitHat →* (ZMod N)ˣ := ((ZHat.res N).toMonoidHom.comp val).toHomUnits

lemma val_res (u : UnitHat) : (res N u : ZMod N) = ZHat.res N (val u) := rfl

lemma continuous_res : Continuous (res N) := by
  have c := (ZHat.continuous_res N).comp continuous_val
  rw [Units.continuous_iff]
  refine ⟨c, ?_⟩
  simp_rw [← map_inv]
  exact c.comp continuous_inv

lemma cast_res {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N) (u : UnitHat) :
    Units.map (ZMod.castHom h (ZMod M)) (res N u) = res M u :=
  Units.ext (ZHat.cast_res h (val u))

lemma res_prime (p : Primes) (u : UnitHat) :
    res p.val u = Units.map (PadicInt.toZMod (p := p.val)) (u p) :=
  Units.ext (ZHat.res_prime p (val u))

lemma ext_res {u v : UnitHat}
    (h : ∀ (N : ℕ) [NeZero N], res N u = res N v) : u = v :=
  val_injective (ZHat.ext_res fun N _ => congrArg Units.val (h N))

lemma res_surjective : Function.Surjective (res N) := by
  have lift (p : Primes) (n : ℕ) (x : ZMod (p.val ^ n)) (h : IsUnit x) :
      ∃ a : ℤ_[p]ˣ, residue p n a = x := by
    by_cases hn : n = 0
    · subst n
      have : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
      exact ⟨1, Subsingleton.elim ..⟩
    obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (residue p n) x
    exact ⟨((isUnit_residue p n hn a).mp h).unit, rfl⟩
  intro x
  choose u hu using fun p => lift p _ (ZHat.cut N p x) (x.isUnit.map _)
  refine ⟨u, Units.ext (ZHat.cut_ext N fun p => ?_)⟩
  rw [val_res, ZHat.cut_res]
  exact hu p

end UnitHat

end OAI.NumberTheory.RankCircuits.XL.Auto
