/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Ramanujan
public import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! # Vanishing on the upper half-plane and at infinity

* `ord z f`: ordinary analytic order.
* `LogQ n f`: polynomial in z with analytic coefficients in q vanishing to
  order ≥ n. In particular `LogQ 0` allows log growth. A periodic function
  of this sort descends holomorphically at q = 0 (with the same order bound).
* `Vanish v n f`: a unified notion at places v of ℍ ∪ {∞}. We work with
  scalar-valued functions. Pieces of an automorphic Wronskian can have log
  growth and need not be periodic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Complex Derivative EisensteinSeries Filter ModularForm
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

local notation "ω" => 2 * π * I

/-- Analytic order at an interior point. -/
def ord (z : ℍ) (f : ℍ → ℂ) : ℕ∞ := analyticOrderAt (f ∘ ofComplex) z

section

variable {f g : ℍ → ℂ}

lemma anOn (hf : MDiff f) : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet

lemma an (hf : MDiff f) (z : ℍ) : AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) := anOn hf _ z.im_pos

variable {z : ℍ}

lemma ord_eq_zero (hf : MDiff f) : ord z f = 0 ↔ f z ≠ 0 := by
  rw [ord, (an hf z).analyticOrderAt_eq_zero, Function.comp_apply, ofComplex_apply]

lemma ord_zero (z : ℍ) : ord z 0 = ⊤ := analyticOrderAt_eq_top.mpr (.of_forall fun _ => rfl)

lemma ord_eq_top (hf : MDiff f) : ord z f = ⊤ ↔ f = 0 := by
  constructor
  · intro h
    have he := (anOn hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_im_gt 0).isPreconnected z.im_pos (analyticOrderAt_eq_top.mp h)
    funext w
    simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using he w.im_pos
  · rintro rfl
    exact ord_zero z

lemma le_ord_add : min (ord z f) (ord z g) ≤ ord z (f + g) :=
  le_analyticOrderAt_add

lemma ord_mul (hf : MDiff f) (hg : MDiff g) :
    ord z (f * g) = ord z f + ord z g :=
  analyticOrderAt_mul (an hf z) (an hg z)

lemma ord_pow (hf : MDiff f) (n : ℕ) : ord z (f ^ n) = n • ord z f :=
  analyticOrderAt_pow (an hf z) n

lemma D_germ (f : ℍ → ℂ) (z : ℍ) :
    D f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun _ => (ω)⁻¹) * deriv (f ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
  rw [Function.comp_apply, normalizedDerivOfComplex, ofComplex_apply_of_im_pos hw]
  rfl

lemma ord_D (hf : MDiff f) (hz : f z = 0) : ord z (D f) + 1 = ord z f := by
  have h₀ : (f ∘ ofComplex) z = 0 := by rw [Function.comp_apply, ofComplex_apply, hz]
  unfold ord
  rw [analyticOrderAt_congr (D_germ f z),
    analyticOrderAt_mul analyticAt_const (an hf z).deriv,
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero two_pi_I_ne_zero), zero_add]
  simpa only [h₀, sub_zero] using (an hf z).analyticOrderAt_deriv_add_one

end

namespace InQ

variable {f f' : ℍ → ℂ} {g g' : ℂ → ℂ}

lemma holo (h : InQ f g) : MDiff f := by
  intro z
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have he : f ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] g ∘ qmap := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, h.eq, ofComplex_apply_of_im_pos hw]
    rfl
  exact ((h.an (norm_qmap_lt z)).differentiableAt.comp _
    (hasDerivAt_qmap z).differentiableAt).congr_of_eventuallyEq he

lemma const (c : ℂ) : InQ (fun _ => c) (fun _ => c) :=
  ⟨fun _ => analyticAt_const, fun _ => rfl⟩

lemma mul (h : InQ f g) (h' : InQ f' g') : InQ (f * f') (g * g') :=
  ⟨fun hq => (h.an hq).mul (h'.an hq), fun z => congrArg₂ (· * ·) (h.eq z) (h'.eq z)⟩

end InQ

local notation "ι" => UpperHalfPlane.coe

/--
Generated from disk functions of order ≥ n by addition and
multiplication by z (or, equivalently, by the universal-cover log q).
-/
inductive LogQ (n : ℕ) : (ℍ → ℂ) → Prop
  | base {f : ℍ → ℂ} {g : ℂ → ℂ} (h : InQ f g) (ho : n ≤ analyticOrderAt g 0) : LogQ n f
  | add {f g : ℍ → ℂ} (hf : LogQ n f) (hg : LogQ n g) : LogQ n (f + g)
  | logMul {f : ℍ → ℂ} (hf : LogQ n f) : LogQ n (ι * f)

namespace LogQ

variable {f g : ℍ → ℂ} {m n : ℕ}

lemma holo (h : LogQ n f) : MDiff f := by
  induction h with
  | base h _ => exact h.holo
  | add _ _ ih ih' => exact ih.add ih'
  | logMul _ ih => exact mdifferentiable_coe.mul ih

lemma of_inQ {a : ℂ → ℂ} (h : InQ f a) : LogQ 0 f := .base h (by simp)

lemma const (c : ℂ) : LogQ 0 (fun _ => c) := of_inQ (.const c)

lemma mul (h : LogQ m f) (h' : LogQ n g) : LogQ (m + n) (f * g) := by
  induction h with
  | base h ho =>
    induction h' with
    | base h' ho' =>
      refine .base (h.mul h') ?_
      rw [analyticOrderAt_mul (h.an (by simp)) (h'.an (by simp)), Nat.cast_add]
      exact add_le_add ho ho'
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | logMul _ ih => rw [mul_left_comm]; exact ih.logMul
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | logMul _ ih => rw [mul_assoc]; exact ih.logMul

end LogQ

/-- Vanishing of holomorphic functions. `none` stands for the cusp. -/
def Vanish (v : Option ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  match v with
  | none => LogQ n f
  | some z => MDiff f ∧ n ≤ ord z f

namespace Vanish

variable {v : Option ℍ} {m n : ℕ} {f g : ℍ → ℂ}

lemma of_log (v : Option ℍ) (h : LogQ 0 f) : Vanish v 0 f := by
  cases v
  · exact h
  · exact ⟨h.holo, by simp⟩

lemma const (c : ℂ) : Vanish v 0 (fun _ => c) := of_log _ (.const _)

lemma mul (h : Vanish v m f) (h' : Vanish v n g) : Vanish v (m + n) (f * g) := by
  cases v
  · exact LogQ.mul h h'
  · refine ⟨h.1.mul h'.1, ?_⟩
    rw [ord_mul h.1 h'.1, Nat.cast_add]
    exact add_le_add h.2 h'.2

variable {α : Type*}

lemma prod (s : Finset α) (F : α → ℍ → ℂ) (N : α → ℕ)
    (h : ∀ i, Vanish v (N i) (F i)) :
    Vanish v (∑ i ∈ s, N i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

end Vanish

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular
