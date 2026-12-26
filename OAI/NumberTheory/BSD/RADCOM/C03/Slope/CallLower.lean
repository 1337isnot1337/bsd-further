/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.SlopeTail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Unconditional convolution call lower bound

Assumes Leibniz formula on regular rectangles. In particular holds for bundle slopes,
without any tensor compatibility assumption.

At each rational threshold `q` adjoin the rectangle `D.hi (t - q) * E.hi q`.
On the tail `z ≥ q` replace the previous affine score by the one for `D.hi (t - q)`.
The integral of each score over the tail is exactly a rectangle score.
Supermodularity bounds the gain by the score increase of the join.
As the finite set of thresholds grows, the scores converge to `D.H (t - z)`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset

namespace Deg

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]

structure ProdLaw (D E F : Deg C.Cut ℝ) (A B : C.Ob) : Prop where
  left : D.FullOn A.full
  right : E.FullOn B.full
  good : F.Good
  reg {x y} : D.Reg x → E.Reg y → F.Reg (x * y)
  deg {x y} : D.Reg x → E.Reg y → F.deg (x * y) = len x * E.deg y + D.deg x * len y

namespace ProdLaw
variable {A B : C.Ob} {D E F : Deg C.Cut ℝ}
variable (h : D.ProdLaw E F A B)
include h

variable [C.ProductLength]

variable {x y : C.Cut}

lemma score_rect (hx : D.Reg x) (hy : E.Reg y) (s t : ℝ) :
    F.score t (x * y) = len x * E.score (t - s) y + D.score s x * len y := by
  unfold score
  rw [h.deg hx hy, Cut.len_mul (h.left.le hx) (h.right.le hy)]
  ring

open MeasureTheory Filter
open Set (Ici Icc EqOn piecewise_eq_of_mem piecewise_eq_of_notMem)
open scoped Topology

variable [C.Complete]

/-- On the tail, the constant term integrates against its mass and the
linear term against the call payoff. Together they give the rectangle score. -/
private lemma integral_score_tail (hx : D.Reg x) (t r : ℝ) :
    (∫ z in Ici r, D.score (t - z) x ∂E.slope.μ) = F.score t (x * E.hi r) := by
  have payoff : (∫ z in Ici r, max (z - r) 0 ∂E.slope.μ) = E.slope.call r := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact max_eq_right (sub_nonpos.mpr (lt_of_not_ge hz).le)
  have affine : EqOn (fun z => D.score (t - z) x)
      (fun z => len x * max (z - r) 0 + D.score (t - r) x) (Ici r) := by
    intro z hz
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr hz)]
    unfold score
    ring
  rw [setIntegral_congr_fun measurableSet_Ici affine,
    integral_add ((E.slope.call_int r).const_mul _).integrableOn (integrable_const _),
    integral_const_mul, payoff, setIntegral_const, smul_eq_mul, h.right.Ici, h.right.call,
    h.score_rect hx (h.right.hi_reg r) (t - r), sub_sub_cancel, (h.right.hi_opt r).2,
    mul_comm (len (E.hi r))]

/-- The score of the cut `w` bounds the integral of the sampled scores `g`.
The last left prefix `x` controls the overlap with each subsequent rectangle. -/
private structure Staircase (D E F : Deg C.Cut ℝ) (B : C.Ob) (t : ℝ) (S : Finset ℚ) where
  w : C.Cut
  x : C.Cut
  g : ℝ → ℝ
  regular : F.Reg w
  left : D.Reg x
  outer : w ≤ x * B.full
  last : ∀ q : ℚ, (∀ p ∈ S, p < q) →
    x ≤ D.hi (t - q) ∧ x * E.hi q ≤ w ∧ EqOn g (fun z => D.score (t - z) x) (Ici (q : ℝ))
  integrable : Integrable g E.slope.μ
  bound : (∫ z, g z ∂E.slope.μ) ≤ F.score t w
  range : ∀ z, g z ∈ Icc 0 (D.H (t - z))
  lower : ∀ q ∈ S, ∀ z : ℝ, (q : ℝ) ≤ z → D.H (t - q) ≤ g z

variable [C.PureRects]

private lemma stair (t : ℝ) (S : Finset ℚ) : Nonempty (Staircase D E F B t S) := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨⟨⊥, ⊥, fun _ => 0, h.good.bot, h.left.bot, bot_le, ?_, integrable_const _,
      ?_, fun z => ⟨le_rfl, h.left.H_nonneg _⟩, ?_⟩⟩
    · intro q _
      simp [score, h.left.deg_bot, Cut.len_bot, EqOn]
    · simp [score, h.good.deg_bot, Cut.len_bot]
    · simp
  | insert q S hq ih =>
    obtain ⟨a⟩ := ih
    obtain ⟨le, inner, old⟩ := a.last q hq
    let u := D.hi (t - q)
    let v := E.hi q
    have hu : D.Reg u := h.left.hi_reg _
    have hv : E.Reg v := h.right.hi_reg _
    have reg := h.reg hu hv
    let f (z : ℝ) := D.score (t - z) u
    have hf : Integrable f E.slope.μ :=
      (integrable_const _).sub (((integrable_const t).sub E.slope.integrable).mul_const _)
    have gain (z : ℝ) (hz : (q : ℝ) ≤ z) : D.H (t - q) ≤ f z := by
      rw [← (h.left.hi_opt (t - q)).2]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (sub_le_sub_left hz t) (Cut.len_nonneg u)) _
    refine ⟨{
      w := a.w ⊔ u * v
      x := u
      g := (Ici (q : ℝ)).piecewise f a.g
      regular := h.good.sup a.regular reg
      left := hu
      outer := sup_le (a.outer.trans (mul_le_mul' le le_rfl)) (mul_le_mul' le_rfl (h.right.le hv))
      last := ?_
      integrable := Integrable.piecewise measurableSet_Ici hf.integrableOn a.integrable.integrableOn
      bound := ?_
      range := ?_
      lower := ?_ }⟩
    · intro r hr
      have qr : (q : ℝ) ≤ r := by exact_mod_cast (hr q (mem_insert_self ..)).le
      refine ⟨h.left.antitone_hi (sub_le_sub_left qr t),
        (mul_le_mul' le_rfl (h.right.antitone_hi qr)).trans le_sup_right, ?_⟩
      intro z hz
      exact piecewise_eq_of_mem (Ici (q : ℝ)) _ _ (qr.trans hz)
    · -- The overlap accounts for the old score on the entire replaced tail.
      have meet : a.w ⊓ (u * v) = a.x * v := by
        refine le_antisymm ((inf_le_inf_right _ a.outer).trans ?_)
          (le_inf inner (mul_le_mul' le le_rfl))
        rw [Cut.mul_inf_mul_cut (h.left.le a.left) (h.left.le hu) le_rfl (h.right.le hv),
          inf_of_le_left le, inf_of_le_right (h.right.le hv)]
      have sorted := h.good.score_supermod a.regular reg t
      rw [meet] at sorted
      have prev := a.bound
      rw [← integral_add_compl measurableSet_Ici a.integrable (s := Ici (q : ℝ)),
        setIntegral_congr_fun measurableSet_Ici old, h.integral_score_tail a.left] at prev
      rw [integral_piecewise measurableSet_Ici hf.integrableOn a.integrable.integrableOn]
      unfold f
      rw [h.integral_score_tail hu]
      linear_combination prev + sorted
    · intro z
      by_cases hz : (q : ℝ) ≤ z
      · rw [piecewise_eq_of_mem (Ici (q : ℝ)) _ _ hz]
        exact ⟨(h.left.H_nonneg _).trans (gain z hz), h.left.score_le_H _ hu⟩
      · rw [piecewise_eq_of_notMem (Ici (q : ℝ)) _ _ hz]
        exact a.range z
    · intro p hp z hz
      by_cases hqz : (q : ℝ) ≤ z
      · rw [piecewise_eq_of_mem (Ici (q : ℝ)) _ _ hqz]
        have pq : (p : ℝ) ≤ q := by
          exact_mod_cast (mem_insert.mp hp).elim le_of_eq (fun h => (hq p h).le)
        exact (h.left.feasible.antitone_H (sub_le_sub_left pq t)).trans (gain z hqz)
      · rw [piecewise_eq_of_notMem (Ici (q : ℝ)) _ _ hqz]
        have ne : p ≠ q := by
          rintro rfl
          exact hqz hz
        exact a.lower p ((mem_insert.mp hp).resolve_left ne) z hz

theorem call_lower (t) : (D.slope * E.slope).call t ≤ F.H t := by
  let a (S : Finset ℚ) := Classical.choice (h.stair t S)
  -- Each sampled threshold below z gives a lower bound that persists as S grows.
  have lim (z : ℝ) : Tendsto (fun S => (a S).g z) atTop (𝓝 (D.H (t - z))) := by
    refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨u, _, hu, tu⟩ := Real.exists_seq_rat_strictMono_tendsto z
      have ht := h.left.feasible.continuous_H.continuousAt.tendsto.comp (tu.const_sub t)
      obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hb)).exists
      filter_upwards [eventually_ge_atTop ({u n} : Finset ℚ)] with S hS
      exact hn.trans_le ((a S).lower _ (hS (mem_singleton_self _)) z (hu n).le)
    · exact .of_forall fun S => ((a S).range z).2.trans_lt hb
  rw [mul_comm, SLaw.call_mul]
  have dom := E.slope.call_mul_int D.slope t
  simp only [h.left.call] at dom ⊢
  refine le_of_tendsto' (tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun S => (a S).integrable.1) ?_ dom (.of_forall lim)) ?_
  · filter_upwards with S
    filter_upwards with z
    rw [Real.norm_of_nonneg ((a S).range z).1]
    exact ((a S).range z).2
  · exact fun S => (a S).bound.trans (h.good.score_le_H _ (a S).regular)

end ProdLaw
end Deg

namespace Coh
variable {W : Coh} [W.Strict] [W.Metric] {A B : W.C.Ob}

theorem Bundle.prodLaw (a : W.Bundle A) (b : W.Bundle B)
    : (W.D A).ProdLaw (W.D B) (W.D (A * B)) (W.η.ob A) (W.η.ob B) where
  left := a.fullOn
  right := b.fullOn
  good := (a.mul b).good
  reg := Reg.mul
  deg := Reg.deg_mul

theorem call_lower (a : W.Bundle A) (b : W.Bundle B)
    : (W.slope A * W.slope B).CallLE (W.slope (A * B)) := by
  intro t
  unfold slope
  rw [(a.mul b).fullOn.call]
  exact (a.prodLaw b).call_lower t

end Coh
end OAI.NumberTheory.BSD.RADCOM
