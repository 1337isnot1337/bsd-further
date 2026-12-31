/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Jet
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Vertical differentiation on Fourier series

The derivation kills holomorphic modular forms of positive congruence level
with period-one expansions and sends E₂ to 1. For fixed b, interpolate in
the lower left entry a. The denominator is 1 + a(z + b), so its contribution
to the derivative at a = 0 is proportional to z + b. The E₂ correction
is independent of b. Two values of b separate these contributions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular

def QField := FractionRing (PowerSeries ℂ)
instance : Field QField := inferInstanceAs (Field (FractionRing (PowerSeries ℂ)))
noncomputable def incl : PowerSeries ℂ →+* QField := algebraMap _ (FractionRing (PowerSeries ℂ))
lemma incl_injective : Function.Injective incl :=
  IsFractionRing.injective _ (FractionRing (PowerSeries ℂ))

structure Vertical (δ : Derivation ℤ QField QField) : Prop where
  vanish : ∀ {N w : ℕ} {s}, 0 < N → s ∈ hol N w → δ (incl s) = 0
  rise : δ (incl e2) = 1

namespace Vertical
open Polynomial
open Matrix in
private def route (a b : ℤ) : SL(2,ℤ) := ⟨!![1, b; a, 1 + a*b], by simp [det_fin_two]; ring⟩

private lemma route_mem (N : ℕ) (a b : ℤ) (ha : (N:ℤ) ∣ a) (hb : (N:ℤ) ∣ b) :
    route a b ∈ Γ(N) := by
  rw [Gamma_mem]
  simp [route, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb]

private def factor : ℂ := 12 * (2 * π * I)⁻¹

/-- The slope at zero splits into a weight term and the vertical derivative. -/
private def Interp (f g : ℍ → ℂ) : Prop :=
  ∃ N : ℤ, N ≠ 0 ∧ ∀ z, ∃ u : ℂ, ∀ b : ℤ, N ∣ b → ∃ P : ℂ[X],
    P.eval 0 = f z ∧ (derivative P).eval 0 = u * ((z : ℂ) + b) + factor * g z ∧
    ∀ a : ℤ, N ∣ a → P.eval (a : ℂ) = f (route a b • z)

private lemma interp_const (c : ℂ) : Interp (fun _ => c) 0 :=
  ⟨1, one_ne_zero, fun _ => ⟨0, fun _ _ => ⟨C c, by simp⟩⟩⟩

variable {f g h k : ℍ → ℂ}

private lemma Interp.neg (hf : Interp f g) : Interp (-f) (-g) := by
  obtain ⟨N, n, r⟩ := hf
  refine ⟨N, n, fun z => ?_⟩
  obtain ⟨u, t⟩ := r z
  refine ⟨-u, fun b hb => ?_⟩
  obtain ⟨P, p, d, e⟩ := t b hb
  refine ⟨-P, by simp [p], ?_, fun a ha => by simp [e a ha]⟩
  simp only [map_neg, eval_neg, d, Pi.neg_apply]
  ring

private lemma Interp.add (hf : Interp f g) (hh : Interp h k) :
    Interp (f + h) (g + k) := by
  obtain ⟨N, n, r⟩ := hf
  obtain ⟨M, m, s⟩ := hh
  have l := dvd_mul_right N M
  have j := dvd_mul_left M N
  refine ⟨N * M, mul_ne_zero n m, fun z => ?_⟩
  obtain ⟨u, t⟩ := r z
  obtain ⟨v, t'⟩ := s z
  refine ⟨u + v, fun b hb => ?_⟩
  obtain ⟨P, p, d, e⟩ := t b (l.trans hb)
  obtain ⟨Q, q, d', e'⟩ := t' b (j.trans hb)
  refine ⟨P + Q, by simp [p, q], ?_, fun a ha => ?_⟩
  · simp only [map_add, eval_add, d, d', Pi.add_apply]
    ring
  · simp [e a (l.trans ha), e' a (j.trans ha)]

private lemma Interp.mul (hf : Interp f g) (hh : Interp h k) :
    Interp (f * h) (f*k + g*h) := by
  obtain ⟨N, n, r⟩ := hf
  obtain ⟨M, m, s⟩ := hh
  have l := dvd_mul_right N M
  have j := dvd_mul_left M N
  refine ⟨N * M, mul_ne_zero n m, fun z => ?_⟩
  obtain ⟨u, t⟩ := r z
  obtain ⟨v, t'⟩ := s z
  refine ⟨f z * v + u * h z, fun b hb => ?_⟩
  obtain ⟨P, p, d, e⟩ := t b (l.trans hb)
  obtain ⟨Q, q, d', e'⟩ := t' b (j.trans hb)
  refine ⟨P * Q, by simp [p, q], ?_, fun a ha => ?_⟩
  · simp only [derivative_mul, eval_add, eval_mul, p, q, d, d', Pi.add_apply, Pi.mul_apply]
    ring
  · simp [e a (l.trans ha), e' a (j.trans ha)]

private lemma Interp.of_zero (hg : Interp 0 g) : g = 0 := by
  obtain ⟨N, n, r⟩ := hg
  have inj : Function.Injective (fun a : ℤ => (↑(N * a) : ℂ)) :=
    fun _ _ e => mul_left_cancel₀ n (Int.cast_injective e)
  funext z
  obtain ⟨u, t⟩ := r z
  have zero (b : ℤ) (hb : N ∣ b) : u * ((z : ℂ) + b) + factor * g z = 0 := by
    obtain ⟨P, -, d, e⟩ := t b hb
    have hp : P = 0 := by
      refine eq_zero_of_infinite_isRoot P ((Set.infinite_range_of_injective inj).mono ?_)
      rintro _ ⟨a, rfl⟩
      exact e _ (dvd_mul_right ..)
    rw [← d, hp, map_zero, eval_zero]
  have h := zero 0 (dvd_zero _)
  rw [Int.cast_zero, add_zero] at h
  have hu : u * N = 0 := by
    linear_combination zero N dvd_rfl - h
  have hn : factor ≠ 0 := mul_ne_zero (by norm_num) (inv_ne_zero two_pi_I_ne_zero)
  simpa [(mul_eq_zero.mp hu).resolve_right (Int.cast_ne_zero.mpr n), hn] using h

private def dpoly (b : ℤ) (z : ℍ) : ℂ[X] := 1 + X * C ((z : ℂ) + b)

private lemma eval_int (a b : ℤ) (z : ℍ) :
    (dpoly b z).eval (a : ℂ) = denom (route a b) z := by
  rw [denom_SL]
  simp [dpoly, route]
  ring

private lemma interp_hol {N w : ℕ} (hn : 0 < N) (f : ModularForm Γ(N) w) :
    Interp f 0 := by
  refine ⟨N, by omega, fun z => ⟨w * f z, fun b hb => ?_⟩⟩
  refine ⟨dpoly b z ^ w * C (f z), by simp [dpoly], ?_, fun a ha => ?_⟩
  · simp [derivative_mul, derivative_pow, dpoly]
    ring
  rw [eval_mul, eval_pow, eval_int, eval_C]
  have s : (⇑f ∣[(w:ℤ)] route a b) z = f z := congrFun
    (SlashInvariantForm.slash_action_eqn f _ ⟨_,route_mem _ a b ha hb,rfl⟩) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at s
  rw [mul_comm, ← s, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero _ _))]

open EisensteinSeries

private lemma interp_e2 : Interp E2 1 := by
  refine ⟨1, one_ne_zero, fun z => ⟨2 * E2 z, fun b _ => ?_⟩⟩
  refine ⟨dpoly b z ^ 2 * C (E2 z) + C factor * X * dpoly b z,
    by simp [dpoly], ?_, fun a _ => ?_⟩
  · simp [derivative_mul, derivative_pow, dpoly]
    ring
  have h := E2_slash (route a b) z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat,
    show route a b 1 0 = a by simp [route]] at h
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_int]
  have hn := denom_ne_zero (route a b) z
  rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 hn) (E2 (route a b • z)), h]
  unfold factor
  field_simp

lemma qchar : CharZero QField := by
  let c := incl.comp (algebraMap ℂ (PowerSeries ℂ))
  constructor
  intro m n h
  exact Nat.cast_injective (c.injective (by rw [map_natCast, map_natCast]; exact h))

theorem exists_vertical : ∃ δ, Vertical δ := by
  let J (s t : PowerSeries ℂ) := ∃ f g : ℍ → ℂ, Shows 1 s f ∧ Shows 1 t g ∧ Interp f g
  have z := Shows.zero 1
  have := qchar
  obtain ⟨δ, hδ⟩ :=
    extend_jet incl incl_injective J ⟨_, _, z, z, interp_const 0⟩
      ⟨_, _, Shows.one _, z, interp_const 1⟩
      (fun ⟨_, _, s, t, i⟩ ⟨_, _, s', t', i'⟩ => ⟨_, _, s.add s', t.add t', i.add i'⟩)
      (fun ⟨_, _, s, t, i⟩ => ⟨_, _, s.neg, t.neg, i.neg⟩)
      (fun ⟨_, _, s, t, i⟩ ⟨_, _, s', t', i'⟩ =>
        ⟨_, _, s.mul s', (s.mul t').add (t.mul s'), i.mul i'⟩)
      (fun ⟨f, g, s, t, i⟩ => by
        obtain rfl := s.unique z
        obtain rfl := i.of_zero
        exact t.series_unique z one_pos)
  exact ⟨
    δ,
    (fun hn ⟨f, hf⟩ => (hδ ⟨_, _, hf, z, interp_hol hn f⟩).trans (map_zero incl)),
    (hδ ⟨_, _, shows_e2, Shows.one _, interp_e2⟩).trans (map_one incl)
  ⟩

end Vertical
end OAI.NumberTheory.RankCircuits.XL.Quasi
