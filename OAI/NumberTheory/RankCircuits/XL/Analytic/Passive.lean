/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Shape
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open FieldChart
open Nat (Primes)

/-- Contains all Nth roots of unity. -/
def HasRoots (K : Subfield ℂ) (N : ℕ) : Prop := ∀ x : ℂ, x ^ N = 1 → x ∈ K

lemma HasRoots.mono {K L : Subfield ℂ} {N : ℕ} (h : HasRoots K N)
    (hle : K ≤ L) : HasRoots L N := fun x hx => hle (h x hx)

lemma HasRoots.of_dvd {K : Subfield ℂ} {m n : ℕ} (h : HasRoots K n) (d : m ∣ n) :
    HasRoots K m := by
  obtain ⟨t, rfl⟩ := d
  exact fun x hx => h x (by rw [pow_mul, hx, one_pow])

lemma HasRoots.top (N : ℕ) : HasRoots ⊤ N := fun _ _ => trivial

lemma HasRoots.of_primitive {K : Subfield ℂ} {N : ℕ} [NeZero N] {ζ : ℂ}
    (h : IsPrimitiveRoot ζ N) (hk : ζ ∈ K) : HasRoots K N := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := h.eq_pow_of_pow_eq_one hx
  exact pow_mem hk i

/-- Klein j in the tower. -/
def jX : X := shape OAI.NumberTheory.Transcendence.MixedTate.Elliptic.j

/-- The test for a horizontal place to be a cusp. -/
def Cusp (v : AbsoluteValue X ℝ) : Prop := 1 < v jX

/-- Levels used here as a rational base curve. -/
def Pedestal (b : ℕ) : Prop := b = 3 ∨ b = 4

lemma Pedestal.large {b : ℕ} (h : Pedestal b) : 3 ≤ b := by
  rcases h with rfl | rfl <;> decide

namespace FieldChart

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-- Two-entry column. -/
abbrev Col (N : ℕ) := ZMod N × ZMod N

/-- Torsion convention: column (a,b) ↔ (a−bτ)/N. -/
def asRow {N : ℕ} (P : Col N) : Row N := ![-P.2, P.1]

def tx {N : ℕ} (P : Col N) := torsion 2 (asRow P)

/-- Ratio of differences of x-coordinates. -/
def ratio {N : ℕ} (P Q R S : Col N) : X := shape ((tx P - tx Q) / (tx R - tx S))

/-- Include into M-torsion when N divides M. -/
def enlarge {N : ℕ} (M : ℕ) (P : Col N) : Col M :=
  let d : ZMod M := ↑(M / N)
  (d * (P.1.val : ZMod M), d * (P.2.val : ZMod M))

end FieldChart

/-- For b=3 or 4: a modular function with single simple pole at infinity. -/
def haupt : ℕ → X := stopDelta fun b => @ratio b (1, 1) (1, 0) (1, 1) (0, 1)

/-- Its finite cusp values. -/
def tips : ℕ → Set ℂ := stopDelta fun b => {c | ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1}

lemma mem_tips {b} {c} : c ∈ tips b ↔
    ∃ v, XPlace v ∧ Cusp v ∧ v (haupt b - constX c) < 1 := by
  rw [tips, stopDelta_eq]; rfl

/-- Standard parameters at cusps of the base curve. -/
def Edge (b : ℕ) (t : X) : Prop := t = (haupt b)⁻¹ ∨ ∃ c ∈ tips b, t = haupt b - constX c

lemma Edge.tip {b} {c} (h : c ∈ tips b) : Edge b (haupt b - constX c) :=
  Or.inr ⟨c, h, rfl⟩

lemma Edge.inv_haupt {b} : Edge b (haupt b)⁻¹ := Or.inl rfl

/-- Characteristic-q reduction for a valuation on constants. -/
structure Reduces (v : AbsoluteValue ℂ ℝ) (q : Primes) : Prop where
  nonarch : IsNonarchimedean v
  small : v q.val < 1

/-- Specification of Gauss on the q-expansion generators. -/
def FieldChart.OnShapes (v : AbsoluteValue ℂ ℝ) (w : AbsoluteValue X ℝ) : Prop :=
  IsNonarchimedean w
    ∧ ∀ g, Works g → IsGreatest (Set.range fun i => v ((qxp (shape g)).coeff i)) (w (shape g))

/--
Gauss absolute value associated to v. For nonarchimedean v;
properties to be proved.
-/
def gaussV (v : AbsoluteValue ℂ ℝ) : AbsoluteValue X ℝ := by
  classical
  letI : Nonempty (AbsoluteValue X ℝ) := ⟨AbsoluteValue.trivial⟩
  exact Classical.epsilon (OnShapes v)

lemma FieldChart.gaussV_spec {v} (h : ∃ w, OnShapes v w) : OnShapes v (gaussV v) :=
  Classical.epsilon_spec h

namespace FieldChart

/-- Reduction mod q^n of a q-adic column. -/
def resCol (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : Col (q.val ^ n) :=
  (Auto.residue q n T.1, Auto.residue q n T.2)

/-- Factor controlling Gauss norm (zero at P=0). -/
def dewdrop {N : ℕ} [NeZero N] (P : Col N) : ℂ := if P.2 = 0 then 1 - ZMod.stdAddChar P.1 else 1

end FieldChart

/--
For q not dividing b, a coordinate of a q^n-torsion point T.
Use third-party b-torsion to normalize, also to translate (the latter
helps make the difference formula clean).
-/
def tooth : ℕ → (q : Primes) → ℕ → (ℤ_[q] × ℤ_[q]) → X :=
  stopDelta fun b q n T =>
    let M := b * q.val ^ n
    let A := @enlarge b M (1, 0)
    let D := @enlarge b M (0, 1)
    ratio (A + enlarge M (resCol q n T)) A D A

/-- q-power torsion version of `dewdrop`. -/
def dew (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) : ℂ := dewdrop (resCol q n T)

lemma dew_eq (q : Primes) (n : ℕ) (T : ℤ_[q] × ℤ_[q]) :
    dew q n T =
      if Auto.residue q n T.2 = 0 then 1 - ZMod.stdAddChar (Auto.residue q n T.1) else 1 := rfl

/-- The unit ball induced on a subfield, as an ambient set. -/
def closedUnit (L : Subfield X) (v : AbsoluteValue X ℝ) : Set X := {x | x ∈ L ∧ v x ≤ 1}

end OAI.NumberTheory.RankCircuits.XL.Analytic
