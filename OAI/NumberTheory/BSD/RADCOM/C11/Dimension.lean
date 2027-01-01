/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Expected
public import OAI.NumberTheory.BSD.RADCOM.HMat.Real
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Amortize
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Mass
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Positive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open MeasureTheory Filter
open scoped BigOperators

section
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem sym₂ [SFinite μ] {f g : α → ℝ} {u v : ℝ} (h : AtMean μ f u) (k : AtMean μ g v)
    : AtMean (μ.prod μ) (fun x => f x.1 * g x.2 + g x.1 * f x.2) (2 * u * v) :=
  ((h.prod k).add (k.prod h)).of_eq (by ring)

private theorem sym₂_zero [SFinite μ] {f g : α → ℝ} (h : AtMean μ f 0) (k : Integrable g μ)
    : AtMean (μ.prod μ) (fun x => f x.1 * g x.2 + g x.1 * f x.2) 0 :=
  (sym₂ h (.auto k)).of_eq (by ring)

private theorem mean_expect {ι : Type} [Fintype ι] (f : ι → α → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    AtMean μ (fun x => 𝔼 i, f i x) (𝔼 i, ∫ x, f i x ∂μ) := by
  simp_rw [Finset.expect_eq_sum_div_card]
  exact ⟨(integrable_finsetSum _ fun i _ => hf i).div_const _,
    by rw [integral_div, integral_finsetSum _ (fun i _ => hf i)]⟩

namespace Doubling

variable {g : α → GVal} {v : α → ℝ} {u : ℝ}
variable (h : GradeLaw u μ g) (hv : MemLp v 2 μ) (he : ∫ x, v x ∂μ = u)

open GradeLaw
include h

/-- The pure determinant terms have zero mean, leaving only cross moments. -/
private theorem detMix (i j k l : Fin 2)
    : AtMean (μ.prod μ)
      (fun x =>
        ((g x.1).g i j + (g x.2).g i j) * ((g x.1).g k l + (g x.2).g k l)
            * ((g x.1).r + (g x.2).r).det
          - (g x.1).g i j * (g x.1).g k l * (g x.1).r.det
          - (g x.2).g i j * (g x.2).g k l * (g x.2).r.det)
      (2 * crossCoeff i j 0 0 u * crossCoeff k l 1 1 u
        + 2 * crossCoeff i j 1 1 u * crossCoeff k l 0 0 u
        - (2 * crossCoeff i j 0 1 u * crossCoeff k l 1 0 u
          + 2 * crossCoeff i j 1 0 u * crossCoeff k l 0 1 u)) := by
  have := h.prob
  have a := h.entry_g_memLp i j
  have b := h.entry_g_memLp k l
  have ab := a.fun_mul (r := 1) b
  have d :=
    (sym₂_zero h.mean_det (a.integrable_mul b)).add
      ((sym₂_zero (h.mean_entry_g i j) (b.integrable_mul (h.det_memLp 2))).add
        (sym₂_zero (h.mean_entry_g k l) (a.integrable_mul (h.det_memLp 2))))
  have block (m n o p : Fin 2) :=
    ((sym₂_zero (h.mean_entry_r m n) (ab.integrable_mul (h.entry_r_memLp o p ∞))).add
        (sym₂_zero (h.mean_entry_r o p) (ab.integrable_mul (h.entry_r_memLp m n ∞)))).add
      ((sym₂ (h.mean_entry_mixed i j m n) (h.mean_entry_mixed k l o p)).add
        (sym₂ (h.mean_entry_mixed i j o p) (h.mean_entry_mixed k l m n)))
  refine (d.add ((block 0 0 1 1).sub (block 0 1 1 0))).congr (Eventually.of_forall fun x => ?_)
    (by ring)
  simp only [Pi.mul_apply, Matrix.det_fin_two, Matrix.add_apply]
  ring

include hv he

/-- The two-block penalty identity, allowing any additive correction D. -/
theorem corrected (β : ℝ) (D : α → ℝ) (hD : Integrable D μ)
    : (∫ x, ((g x.1 + g x.2).penalty β (v x.1 + v x.2) - (D x.1 + D x.2)) ∂μ.prod μ)
      = 2 * (∫ x, ((g x).penalty β (v x) - D x) ∂μ) - β * u ^ 2 := by
  have := h.prob
  have m := AtMean.auto ((h.integrable_penalty β hv).sub hD)
  have pair := (m.comp measurePreserving_fst).add (m.comp measurePreserving_snd)
  have mv : AtMean μ v u := ⟨hv.integrable (by norm_num), he⟩
  have mix (i j) :=
    ((sym₂ mv (h.mean_entry_mixed i j i j)).add
      (sym₂_zero (h.mean_entry_g i j) (hv.integrable_mul (h.entry_r_memLp i j 2)))).add
      (sym₂_zero (h.mean_entry_r i j) (hv.integrable_mul (h.entry_g_memLp i j)))
  have cash := ((mix 0 0).add (mix 1 1)).add ((mix 0 1).const_mul (2 * β))
  have q := (detMix h 0 0 1 1).sub ((detMix h 0 1 0 1).const_mul β)
  apply AtMean.eq
  refine (pair.add (((sym₂ mv mv).sub cash).add q)).congr (Eventually.of_forall fun _ => ?_) ?_
  · simp only [Pi.sub_apply, Pi.mul_apply, GVal.penalty, GVal.cash, GVal.q, GVal.add_r, GVal.g,
      Prod.fst_add, Matrix.add_apply]
    ring
  · simp [crossCoeff]
    ring

end Doubling
end

/-!
## Single-word strain

A scalar statistic witnessing dimension saturation. Its upper bound
if no real full basis is seen is strictly negative quadratic in
word size (sign average of the moment inequality and trace vs rank).
On the other hand strain doubles upon doubling the word,
using independent marginals and the two-block identity.
-/

open Energy

set_option synthInstance.maxSize 1024

variable {I : Type}

def SVal.gram (x : SVal I) : HMat I := x.1 1

@[fun_prop]
theorem SVal.continuous_gram : Continuous (SVal.gram (I := I)) := by
  unfold SVal.gram
  fun_prop

namespace Dimension

section
variable [Fintype I]

def diagCost (H : HMat I) : ℝ := 2 * ∑ i, (H i i).re ^ 2

def strain (β : ℝ) (μ : Measure (SVal I)) : ℝ :=
  (∫ x, x.total.penalty β x.gram.tr - diagCost x.gram ∂μ) + β / 2 * (Fintype.card I * β⁻¹) ^ 2

structure Law (β : ℝ) (μ : Measure (SVal I)) : Prop where
  expected : Spectrum.Expected β μ
  mass : ∀ᵐ x ∂μ, IsMass x.1
  grade : GradeLaw (Fintype.card I * β⁻¹) μ SVal.total

section Signs
open PermCharge

variable [DecidableEq I]

private theorem fourth (i j k l : I) (hij : i ≠ j)
    : (𝔼 s, signVec s i * signVec s j * (signVec s k * signVec s l))
      = (if l = j ∧ k = i then 1 else 0) + (if l = i ∧ k = j then 1 else 0) := by
  have cancel (s : I → ZMod 2) (m : I) :
      signVec s i * signVec s j * (signVec s i * signVec s m) = signVec s m * signVec s j := by
    rw [mul_mul_mul_comm, signVec_mul_self, one_mul, mul_comm]
  by_cases hk : k = i
  · subst k
    simp [cancel, expect_signVec_mul, hij]
  by_cases hl : l = i
  · subst l
    have swap (s : I → ZMod 2) :=
      (congrArg (signVec s i * signVec s j * ·) (mul_comm (signVec s k) (signVec s i))).trans
        (cancel s k)
    simp [swap, expect_signVec_mul, hk]
  let f (s) := signVec s i * signVec s j * (signVec s k * signVec s l)
  have h : (𝔼 s, -f s) = 𝔼 s, f s := by
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single i 1)) _ _ (fun s => ?_)
    simp [f, signVec, signVal_add, hk, hl, Ne.symm hij]
  rw [Finset.expect_neg_distrib] at h
  simp only [hk, hl, and_false, false_and, ↓ reduceIte, add_zero]
  linarith

private def test (H : HMat I) (s : I → ZMod 2) := ∑ i, ∑ j, signVec s i * signVec s j * (H i j).re

private theorem mean_test (H : HMat I) : (𝔼 s, test H s) = H.tr := by
  unfold test
  simp_rw [Finset.expect_sum_comm, ← Finset.expect_mul, expect_signVec_mul]
  simp [HMat.tr, QMat.tr_fintype]

private theorem mean_mul (H : HMat I) (i j : I)
    : (𝔼 s, signVec s i * signVec s j * test H s)
      = (if j = i then H.tr - 2 * (H i i).re else 0) + 2 * (H i j).re := by
  by_cases hij : j = i
  · subst j
    simp [mean_test]
  unfold test
  simp_rw [Finset.mul_sum, ← mul_assoc (signVec _ i * signVec _ j) _ (H _ _).re,
    Finset.expect_sum_comm, ← Finset.expect_mul, fourth i j _ _ (Ne.symm hij)]
  simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
  simp [ite_and, hij]
  rw [← H.star_apply i j, two_mul]
  simp

private theorem mean_test_sq (H : HMat I)
    : (𝔼 s, test H s ^ 2) = H.tr ^ 2 - diagCost H + 2 * (HMat.real H).dot (HMat.real H) := by
  have hm (s) : test H s ^ 2 = ∑ i, ∑ j, signVec s i * signVec s j * test H s * (H i j).re := by
    rw [sq]
    conv_lhs => arg 1; unfold test
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  simp_rw [hm, Finset.expect_sum_comm, ← Finset.expect_mul, mean_mul]
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓ reduceIte]
  simp only [diagCost, sq, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    SymMat.dot_entries, HMat.real_apply]
  rw [show ∑ i, (H i i).re = H.tr by simp [HMat.tr, QMat.tr_fintype]]

private theorem mean_penalty (β : ℝ) (y : GVal) (H : HMat I)
    : (𝔼 s, y.penalty β (test H s))
      = y.penalty β H.tr - diagCost H + 2 * (HMat.real H).dot (HMat.real H) := by
  unfold GVal.penalty
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, mean_test_sq, ← Finset.expect_mul,
    mean_test, Finset.expect_const Finset.univ_nonempty]
  ring

private def signInt (s : I → ZMod 2) (i : I) : ℤ := if s i = 0 then 1 else -1

omit [DecidableEq I] in
private theorem test_eq (x : SVal I) (h : IsMass x.1) (s : I → ZMod 2)
    : test x.gram s = SVal.mass (signInt s) x := by
  have hs (i) : (signInt s i : ℝ) = signVec s i := by simp [signInt, signVec, signVal]
  have hd : QMat.diag (fun i : I => ones i ()) = 1 := QMat.diag_one
  rw [SVal.mass, Gram.mass_int_quad h, hd, HMat.pull_one]
  simp only [test, SVal.gram, SymMat.ev_eq, dotProduct, Matrix.mulVec, Finset.mul_sum,
    HMat.real_apply, hs, mul_assoc, mul_comm]

namespace Law

variable {β : ℝ} {μ : Measure (SVal I)} (h : Law β μ)
include h

omit [DecidableEq I] in
private theorem moment_test (s)
    : MomentClaim β (Fintype.card I * β⁻¹) μ SVal.total (fun x => test x.gram s) := by
  have he : (fun x => test x.gram s) =ᵐ[μ] SVal.mass (signInt s) :=
    h.mass.mono fun x hx => test_eq x hx s
  have m := h.expected (signInt s) (fun i => by unfold signInt; split <;> simp)
  exact ⟨m.memLp.ae_eq he.symm, (integral_congr_ae he).trans m.mean,
    (integral_congr_ae (he.mono fun _ hx => congrArg _ hx)).trans_le m.bound⟩

theorem trace_memLp : MemLp (fun x => x.gram.tr) 2 μ := by
  simp_rw [← mean_test, Finset.expect_eq_sum_div_card, div_eq_mul_inv]
  exact (memLp_finsetSum _ fun s _ => (h.moment_test s).memLp).mul_const _

theorem trace_mean : ∫ x, x.gram.tr ∂μ = Fintype.card I * β⁻¹ := by
  have := h.grade.prob
  have avg := mean_expect (μ := μ) (fun s (x : SVal I) => test x.gram s)
    (fun s => (h.moment_test s).memLp.integrable (by norm_num))
  simp_rw [← mean_test, avg.eq, fun s => (h.moment_test s).mean]
  exact Finset.expect_const Finset.univ_nonempty _

end Law
end Signs

namespace Law
variable {β : ℝ} {μ : Measure (SVal I)} (h : Law β μ)
include h

theorem gram_nonneg : ∀ᵐ x ∂μ, 0 ≤ x.gram := h.mass.mono fun _ hx => Gram.mass_nonneg hx _

theorem diagonal_memLp (i : I) : MemLp (fun x => x.gram.diagonal i) 2 μ := by
  classical
  refine h.trace_memLp.mono ?_ ?_
  · exact ((HMat.continuous_diagonal i).comp SVal.continuous_gram).measurable.aestronglyMeasurable
  · filter_upwards [h.gram_nonneg] with x hx
    rw [Real.norm_of_nonneg (HMat.diagonal_nonneg hx i), Real.norm_of_nonneg (HMat.tr_nonneg hx),
      HMat.tr_fintype]
    exact Finset.single_le_sum (f := x.gram.diagonal)
      (fun j _ => HMat.diagonal_nonneg hx j)
      (Finset.mem_univ i)

theorem integrable_diagCost : Integrable (fun x => diagCost x.gram) μ := by
  simp only [diagCost, sq]
  exact (integrable_finsetSum _
    (fun i _ => (h.diagonal_memLp i).integrable_mul (h.diagonal_memLp i))).const_mul _

open scoped RealInnerProductSpace

omit h in
private theorem young (H : HMat I) (t : ℝ)
    : 2 * t * H.tr - t ^ 2 * H.rePart.mat.rank ≤ (HMat.real H).dot (HMat.real H) := by
  let A := SymMat.toHMat (HMat.real H)
  let P : HMat I := ⟨A.mat.rowProj, A.mat.adj_rowProj⟩
  have hP : P.mat = A.mat.rowProj := rfl
  have h₁ : ⟪P,P⟫ = (H.rePart.mat.rank : ℝ) := by
    rw [HMat.inner_eq_tr, hP, QMat.rowProj_mul_self, QMat.tr_rowProj, ← HMat.toHMat_real]
  have h₂ : ⟪A,P⟫ = H.tr := by
    rw [HMat.inner_eq_tr, hP, QMat.mul_rowProj]
    exact (SymMat.tr_toHMat _).trans (HMat.tr_real H)
  have q : 0 ≤ ⟪A - t • P, A - t • P⟫ := real_inner_self_nonneg
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h₁, (real_inner_comm A P).trans h₂, h₂] at q
  rw [← SymMat.toHMat_dot]
  change _ ≤ ⟪A,A⟫
  linarith

open Doubling

/-- Strict quadratic deficit in the absence of maximal real rank. -/
theorem strain_bound
    {a : ℕ} (ha : 0 < a) (hb : β = (a : ℝ)⁻¹) (small : ∀ᵐ x ∂μ, x.gram.rePart.mat.rank < 4*a)
    : strain β μ ≤ - (Fintype.card I : ℝ) ^ 2 / 8 := by
  classical
  have := h.grade.prob
  let m : ℝ := Fintype.card I
  let t := m / 4
  let D (x : SVal I) := x.total.penalty β x.gram.tr - diagCost (SVal.gram (I := I) x)
  let B (s : I → ZMod 2) (x : SVal I) := x.total.penalty β (test x.gram s)
  have hD : Integrable D μ := (h.grade.integrable_penalty _ h.trace_memLp).sub h.integrable_diagCost
  have hB s : Integrable (B s) μ := h.grade.integrable_penalty _ (h.moment_test s).memLp
  have fact : (∫ x, D x ∂μ) + 2 * (2 * t * (m * β⁻¹) - t ^ 2 * (4 * (a : ℝ) - 1)) ≤ 0 := by
    have v : AtMean μ (fun x => x.gram.tr) (m * β⁻¹) :=
      ⟨h.trace_memLp.integrable (by norm_num), h.trace_mean⟩
    have k (c : ℝ) : AtMean μ (fun _ => c) c := ⟨integrable_const _, by simp⟩
    have low :=
      (AtMean.auto hD).add (((v.const_mul (2 * t)).sub (k (t ^ 2 * (4 * (a : ℝ) - 1)))).const_mul 2)
    have avg := mean_expect B hB
    have upper := avg.eq.trans_le (Finset.expect_le Finset.univ_nonempty
      (fun s _ => (h.moment_test s).bound))
    refine low.eq.symm.trans_le ((integral_mono_ae low.integrable avg.integrable ?_).trans upper)
    filter_upwards [small] with x hx
    dsimp only [B, D]
    rw [mean_penalty]
    have hr : (x.gram.rePart.mat.rank : ℝ) + 1 ≤ 4 * (a : ℝ) := by exact_mod_cast hx
    gcongr
    refine le_trans ?_ (young x.gram t)
    gcongr
    exact le_sub_iff_add_le.mpr hr
  have e : β * (m * β⁻¹) ^ 2 = m ^ 2 * a := by
    rw [hb, inv_inv]
    field_simp
  change (∫ x, D x ∂μ) + β / 2 * (m * β⁻¹) ^ 2 ≤ - m ^ 2 / 8
  unfold t at fact
  have hi : β⁻¹ = (a : ℝ) := by rw [hb, inv_inv]
  rw [hi] at fact e ⊢
  linarith only [fact, e]

/-- Double-word readout through its two principal blocks. -/
theorem doubles
    : (∫ x, ((x.1.total + x.2.total).penalty β (x.1.gram.tr + x.2.gram.tr) -
        (diagCost x.1.gram + diagCost x.2.gram)) ∂(μ.prod μ))
        + β / 2 * (Fintype.card (I ⊕ I) * β⁻¹) ^ 2
      = 2 * strain β μ := by
  classical
  rw [corrected h.grade h.trace_memLp h.trace_mean β
      (fun x => diagCost x.gram)
      h.integrable_diagCost,
    strain, Fintype.card_sum, Nat.cast_add]
  ring

end Law
end

variable {J K : Type}

abbrev Profile (I : Type) := HMat I × (I → GVal)

/-- Read a subword Gram with grades. -/
def select [Finite J] (f : J → I) (x : SVal I) : Profile J := (x.gram.select f, x.2 ∘ f)

def profile (x : SVal I) : Profile I := (x.gram, x.2)

def twoProfiles (x : SVal I × SVal J) := (profile x.1, profile x.2)

def parts [Finite J] [Finite K] (e : J ⊕ K ≃ I) (x : SVal I) :=
  (select (e ∘ Sum.inl) x, select (e ∘ Sum.inr) x)

/-- Family of spectral distributions on all nonempty words. -/
structure Series where
  law (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Measure (SVal I)

structure Series.Valid (s : Series) (β : ℝ) : Prop where
  stat (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : Law β (s.law I)
  marginal
    {I J K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (e : J ⊕ K ≃ I)
    : (s.law I).map (parts e) = ((s.law J).prod (s.law K)).map twoProfiles

section Finite
variable [Finite I] [Finite J] [Finite K]

@[fun_prop]
theorem measurable_select (f : J → I) : Measurable (select f) := by
  unfold select
  apply Continuous.measurable
  fun_prop

@[fun_prop]
theorem measurable_parts (e : J ⊕ K ≃ I) : Measurable (parts e) :=
  (measurable_select _).prodMk (measurable_select _)

@[fun_prop]
theorem measurable_profile : Measurable (profile (I := I)) :=
  (SVal.continuous_gram.prodMk continuous_snd).measurable

@[fun_prop]
theorem measurable_twoProfiles : Measurable (twoProfiles (I := I) (J := J)) :=
  (measurable_profile.comp measurable_fst).prodMk (measurable_profile.comp measurable_snd)

/-- Full row event (real Gram positive definite). -/
def full : Set (HMat I) := {H | H.rePart.PosDef}

theorem isOpen_full : IsOpen (full (I := I)) := by
  cases nonempty_fintype I
  simp only [full, ← HMat.toHMat_real]
  exact HMat.isOpen_posDef.preimage (Energy.SymMat.toHMat.continuous.comp HMat.real.continuous)

end Finite

section Read
variable [Fintype I]

@[fun_prop]
theorem continuous_diagCost : Continuous (diagCost (I := I)) := by
  change Continuous (fun H : HMat I => 2 * ∑ i, H.diagonal i ^ 2)
  fun_prop

private def read (β : ℝ) (y : Profile I × Profile I) :=
  ((∑ i, y.1.2 i) + (∑ i, y.2.2 i)).penalty β (y.1.1.tr + y.2.1.tr)
    - (diagCost y.1.1 + diagCost y.2.1)

private theorem penalty_continuous (β : ℝ)
    : Continuous (fun x : GVal × ℝ => x.1.penalty β x.2) := by
  unfold GVal.penalty GVal.q GVal.cash
  fun_prop

private theorem measurable_read (β : ℝ) : Measurable (read (I := I) β) := by
  apply Continuous.measurable
  unfold read
  refine Continuous.sub ((penalty_continuous β).comp (Continuous.prodMk ?_ ?_)) ?_
  all_goals fun_prop

private theorem read_parts (β) (x : SVal (I ⊕ I))
    : read β (parts (.refl (I ⊕ I)) x) = x.total.penalty β x.gram.tr - diagCost x.gram := by
  simp [parts, select, read, SVal.total, HMat.tr, QMat.tr_fintype, diagCost, Fintype.sum_sum_type,
    mul_add]

end Read

namespace Series.Valid

variable [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype J] [DecidableEq J] [Nonempty J]
variable [Fintype K] [DecidableEq K] [Nonempty K]
variable {s : Series} {β : ℝ} (h : s.Valid β)
include h

theorem doubling : strain β (s.law (I ⊕ I)) = 2 * strain β (s.law I) := by
  rw [strain]
  simp_rw [← read_parts]
  have m := measurable_read (I := I) β
  rw [← integral_map (measurable_parts (.refl (I ⊕ I))).aemeasurable m.aestronglyMeasurable,
    h.marginal, integral_map measurable_twoProfiles.aemeasurable m.aestronglyMeasurable]
  exact (h.stat I).doubles

private theorem select_left (e : J ⊕ K ≃ I) (bad : ∀ᵐ y ∂s.law J, y.gram ∉ full)
    : ∀ᵐ x ∂s.law I, x.gram.select (e ∘ Sum.inl) ∉ full := by
  have := (h.stat K).grade.prob
  have m : MeasurableSet {y : Profile J × Profile K | y.1.1 ∉ full} :=
    (isOpen_full.measurableSet.preimage (measurable_fst.comp measurable_fst)).compl
  refine (ae_map_iff (measurable_parts e).aemeasurable m).mp ?_
  rw [h.marginal]
  exact (ae_map_iff measurable_twoProfiles.aemeasurable m).mpr
    (measurePreserving_fst.quasiMeasurePreserving.ae bad)

private theorem small (hcard : Fintype.card J < Fintype.card I) (bad : ∀ᵐ y ∂s.law J, y.gram ∉ full)
    : ∀ᵐ x ∂s.law I, x.gram.rePart.mat.rank < Fintype.card J := by
  have all : ∀ᵐ x ∂s.law I, ∀ f : J ↪ I, x.gram.select f ∉ full := by
    refine ae_all_iff.mpr fun f => ?_
    classical
    have hn : ¬ Function.Surjective f := fun hf => hcard.not_ge (Fintype.card_le_of_surjective _ hf)
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have : Nonempty ↥((Set.range f)ᶜ) := ⟨⟨i, hi⟩⟩
    let e : J ⊕ ↥((Set.range f)ᶜ) ≃ I :=
      (Equiv.sumCongr (Equiv.ofInjective _ f.injective) (.refl _)).trans (Equiv.Set.sumCompl _)
    exact h.select_left e bad
  filter_upwards [all, (h.stat I).gram_nonneg] with x hx pos
  by_contra! low
  obtain ⟨f, hf⟩ :=
    x.gram.rePart.mat.exists_select_row (η := J) (by simpa [Nat.card_eq_fintype_card] using low)
  apply hx f
  change (x.gram.select f).rePart.PosDef
  rw [show (x.gram.select f).rePart = x.gram.rePart.select f by ext i j <;> simp]
  refine (HMat.posDef_select_iff ?_ _).mpr hf
  rw [← HMat.toHMat_real, Energy.SymMat.toHMat_nonneg]
  exact HMat.real_nonneg pos

/-- Positive probability of a full real block at saturation size. -/
theorem fill {a : ℕ} (ha : 0 < a) (hb : β = (a : ℝ)⁻¹) (hj : Fintype.card J = 4 * a)
    : 0 < (s.law J) {x | x.gram ∈ full} := by
  by_contra! hn
  have bad : ∀ᵐ y ∂s.law J, y.gram ∉ full := ae_iff.mpr (by simpa using le_antisymm hn bot_le)
  -- Doubling preserves strain per letter. At each doubled size the quadratic
  -- deficit would bound that same quantity by minus one eighth of the size.
  have deficit (n : ℕ) :
      ∀ I : Type, ∀ [Fintype I] [DecidableEq I] [Nonempty I],
        Fintype.card J < Fintype.card I →
          strain β (s.law I) / Fintype.card I ≤ -(2 ^ n * (Fintype.card I : ℝ)) / 8 := by
    induction n with
    | zero =>
      intro I _ _ _ hi
      have hs := h.small hi bad
      rw [hj] at hs
      have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hp, pow_zero]
      linarith only [(h.stat I).strain_bound ha hb hs]
    | succ n ih =>
      intro I _ _ _ hi
      have larger : Fintype.card J < Fintype.card (I ⊕ I) := by
        rw [Fintype.card_sum]
        omega
      have doubled := ih (I ⊕ I) larger
      rw [h.doubling, Fintype.card_sum, Nat.cast_add, ← two_mul,
        mul_div_mul_left _ _ two_ne_zero] at doubled
      rw [pow_succ]
      linarith only [doubled]
  -- Start above the saturation size and test only the sizes obtained by doubling.
  let size : ℝ := Fintype.card (J ⊕ J)
  have hp : 0 < size := by
    unfold size
    exact_mod_cast Fintype.card_pos
  have larger : Fintype.card J < Fintype.card (J ⊕ J) := by
    rw [Fintype.card_sum]
    exact lt_add_of_pos_right _ Fintype.card_pos
  let sizes := Set.range fun n : ℕ => 2 ^ n * size
  have hu : ¬ BddAbove sizes := by
    refine not_bddAbove_iff.mpr fun M => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / size) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨_, ⟨n, rfl⟩, (div_lt_iff₀ hp).mp hn⟩
  have slope : (0 : ℝ) ≤ -1 / 8 := by
    apply slope_nonneg_of_unbounded (a := -(strain β (s.law (J ⊕ J)) / size)) hu
    rintro _ ⟨n, rfl⟩
    dsimp only [size]
    linarith only [deficit n (J ⊕ J) larger]
  norm_num at slope

end Series.Valid
end Dimension
end OAI.NumberTheory.BSD.RADCOM.C11
