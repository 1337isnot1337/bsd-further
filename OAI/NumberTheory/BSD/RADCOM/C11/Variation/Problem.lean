/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellEnergy
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Calls
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.SystemClosed
import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-! Positive definite vertical optimization problem for the variation argument. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell

abbrev vertical (c : Cell L D) (Y : HMat D) (T : F L) := (c.test Y).charge T 1

abbrev winner (c : Cell L D) (Y : HMat D) (T : F L) := (c.vertical Y T).opt

structure Problem (c : Cell L D) (β : Beta) (e : QEuler D) (Y : HMat D) (T : F L) : Prop where
  base : c.Base
  fit : c.Fit β
  dual : c.Dual β e
  charge : c.d.FinReg T
  pd : Y.PosDef
  test : (c.test Y).EGood
  adm : c.d.Adm (c.winner Y T)

variable {c : Cell L D} {β : Beta} {e : QEuler D}

variable {T : F L}

lemma Base.problem [Fintype D] [DecidableEq D] (h : c.Base) (hf : c.Fit β)
    (hd : c.Dual β e) (ht : c.d.FinReg T)
    {X : β.Form (D × Fin 4)} (hx : X.PD) : c.Problem β e (β.ease X) T := by
  have hg := h.system hf
  have hg' : (c.test (β.ease X)).EGood := by
    rw [← realify_test]
    exact hg.testPD hx
  refine ⟨h, hf, hd, ht, ?_, hg', ?_⟩
  · obtain ⟨ε, hε, hε'⟩ := hx.boundary
    have b := β.ease_monotone hε'
    rw [map_smul, β.ease_one, smul_smul] at b
    exact (HMat.posDef_one.smul (by positivity)).of_le b
  · rw [← adm_realify β, ← hg.adm_testPD hx, realify_test, ← Deg.adm_charge T 1]
    exact (hg'.charge T zero_le_one).adm_opt

namespace Problem
variable {Y : HMat D} (h : c.Problem β e Y T)
include h

lemma good : (c.vertical Y T).EGood := h.test.charge T zero_le_one

lemma reg (r) : c.d.Reg (cut (c.winner Y T) r) :=
  (h.good.opt_cut r).1

lemma best (r) {U} (hu : c.d.Reg U) :
    (c.vertical Y T).score r U ≤
      (c.vertical Y T).score r (cut (c.winner Y T) r) :=
  (h.good.score_le_H r hu).trans (h.good.opt_cut r).2.ge

/-- A cut at strike `t` stays optimal at `t + a` after adding the test degree
if its increase from the cut to each regular object is at most `a` times the length change. -/
private lemma shifted_cut {t a : ℝ} {V : L} (hv : cut T t = V)
    (bound : ∀ U, c.d.Reg U →
      (c.test Y).deg U - (c.test Y).deg V ≤ a * (len U - len V)) :
    (c.vertical Y T).Opt (t + a) V := by
  subst V
  refine h.good.full.opt_iff.mpr ⟨h.charge.reg t, ?_⟩
  intro U hu
  have score := flagLaw.le_call T t U
  rw [← flagLaw.call_cut] at score
  simp only [vertical, Deg.score, Deg.deg_charge, smul_eq_mul, mul_one]
  linarith only [score, bound U hu]

lemma ends [Finite D] :
    ∃ l r, (∀ s < l, cut (c.winner Y T) s = ⊤) ∧
      (∀ s > r, cut (c.winner Y T) s = ⊥) := by
  obtain ⟨l, hl⟩ := h.charge.simple.top_mem
  obtain ⟨r, hr⟩ := h.charge.simple.bot_mem
  -- The two sides of the test bound shift the endpoint strikes by opposite amounts.
  let b := β.val⁻¹ * Y.tr
  have hb : 0 ≤ b := mul_nonneg (inv_nonneg.mpr β.pos.le) (HMat.tr_nonneg h.pd.nonneg)
  have low : (c.vertical Y T).Opt (l + -b) ⊤ := by
    apply h.shifted_cut hl
    intro U hu
    have zero : (c.test Y).deg ⊤ = 0 := by simp [h.fit.top]
    rw [zero, sub_zero, neg_mul, ← mul_neg, neg_sub]
    exact (h.base.test_le h.fit h.pd.nonneg hu).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have high : (c.vertical Y T).Opt (r + b) ⊥ := by
    apply h.shifted_cut hr
    intro U hu
    rw [h.test.deg_bot, len_bot, sub_zero, sub_zero]
    exact (h.base.test_le h.fit h.pd.nonneg hu).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  refine ⟨l + -b, r + b, ?_, ?_⟩
  · intro s hs
    exact top_unique (h.good.full.opt_le (h.good.opt_cut s) low hs)
  · intro s hs
    exact bot_unique (h.good.full.opt_le high (h.good.opt_cut s) hs)

lemma solve [Finite D] (x : QCol D) : ∃ u : QCol D, Y.mat * u = x := by
  refine ⟨Y⁻¹.mat * x, ?_⟩
  rw [← QMat.mul_assoc, h.pd.mul_inv, QMat.one_mul]

omit [RankLat L] h in
lemma cost {y u : QCol D} {t s : ℝ} (ht : 0 < t) (hy : t • y.cov ≤ Y)
    (hu : Y.mat * u = s • y) : Y.quad u ≤ s^2 / t := by
  have h₁ : ⟪u, y⟫^2 ≤ ‖y.adj * u‖^2 := by
    have eq : ⟪u, y⟫ = ⟪y.adj * u, 1⟫ := by
      rw [QMat.inner_mul_left, QMat.adj_adj, QMat.mul_one]
    rw [eq]
    apply sq_le_sq.mpr
    rw [abs_norm]
    simpa [QMat.norm_one] using abs_real_inner_le_norm (y.adj * u) 1
  have h₂ := HMat.quad_le hy u
  rw [HMat.smul_quad, QMat.cov_quad] at h₂
  have h₃ : Y.quad u = s * ⟪u, y⟫ := by rw [HMat.quad_eq_inner, hu, real_inner_smul_right]
  rw [le_div_iff₀ ht, h₃]
  have le := (mul_le_mul_of_nonneg_left h₁ ht.le).trans h₂
  rw [h₃] at le
  linarith [mul_le_mul_of_nonneg_left le ht.le, sq_nonneg (s - t * ⟪u, y⟫)]

end Problem
end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
