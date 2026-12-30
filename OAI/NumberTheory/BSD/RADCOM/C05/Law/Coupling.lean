/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.AvgLimits
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Deck
open Filter Topology

structure Coupling (D E : Deck) where
  w : D.α → E.α → ℝ
  nonneg : ∀ a b, 0 ≤ w a b
  left : ∀ a, ∑ b, w a b = D.w a
  right : ∀ b, ∑ a, w a b = E.w b

namespace Coupling

section
variable {D E : Deck} (c : Coupling D E)

def joint : Deck where
  α := D.α × E.α
  w p := c.w p.1 p.2
  nonneg _ := c.nonneg ..
  sum := by rw [Fintype.sum_prod_type]; simp only [c.left, D.sum]

theorem avg_joint (f : D.α × E.α → ℝ) : c.joint.avg f = ∑ a, ∑ b, c.w a b * f (a,b) :=
  Fintype.sum_prod_type _

theorem avg_joint' (f : D.α × E.α → ℝ) : c.joint.avg f = ∑ b, ∑ a, c.w a b * f (a,b) := by
  rw [avg_joint]
  exact Finset.sum_comm

theorem avg_left (f : D.α → ℝ) : (c.joint.avg fun p => f p.1) = D.avg f := by
  rw [avg_joint]
  simp only [← Finset.sum_mul, c.left, avg]

theorem avg_right (f : E.α → ℝ) : (c.joint.avg fun p => f p.2) = E.avg f := by
  rw [avg_joint']
  simp only [← Finset.sum_mul, c.right, avg]

variable (wpos : ∀ b, 0 < E.w b)

def given (b : E.α) : Deck where
  α := D.α
  w a := (E.w b)⁻¹ * c.w a b
  nonneg _ := mul_nonneg (inv_nonneg.mpr (wpos _).le) (c.nonneg ..)
  sum := by rw [← Finset.mul_sum, c.right, inv_mul_cancel₀ (wpos b).ne']

def cond (f : D.α → ℝ) (b : E.α) : ℝ := (c.given wpos b).avg f

theorem avg_given (f : D.α → E.α → ℝ)
    : (E.avg fun b => (c.given wpos b).avg fun a => f a b) = c.joint.avg fun p => f p.1 p.2 := by
  rw [avg_joint']
  unfold avg
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  change ∑ a : D.α, E.w b * ((E.w b)⁻¹ * c.w a b * f a b) = _
  simp only [← mul_assoc, mul_inv_cancel₀ (wpos b).ne', one_mul]

theorem avg_cond_pow_le (f : D.α → ℝ) (n : ℕ)
    : (E.avg fun b => |c.cond wpos f b| ^ n) ≤ D.avg fun a => |f a| ^ n := by
  rw [← c.avg_left]
  rw [← c.avg_given wpos (fun a _ => |f a| ^ n)]
  exact E.avg_le fun b => (c.given wpos b).avg_pow_le f n

theorem avg_cond_dist_sq_le (f : D.α → ℝ) (g : E.α → ℝ)
    : (E.avg fun b => (c.cond wpos f b - g b) ^ 2) ≤ c.joint.avg fun p => (f p.1 - g p.2) ^ 2 := by
  rw [← c.avg_given wpos (fun a b => (f a - g b) ^ 2)]
  apply E.avg_le
  intro b
  simpa only [cond, avg_sub, avg_const] using (c.given wpos b).avg_sq_le (fun a => f a - g b)

end
end Coupling

section
variable {ι : Type*}

/--
Two scalar variables on varying finite distributions are asymptotically
matchable in mean square.
-/
def Match (l : Filter ι) (D E : ι → Deck) (f : ∀ i, (D i).α → ℝ) (g : ∀ i, (E i).α → ℝ) : Prop :=
  ∃ c : ∀ i, Coupling (D i) (E i), Tiny l (fun i => (c i).joint) fun i p => f i p.1 - g i p.2

variable {l : Filter ι} {D E : ι → Deck} {f : ∀ i, (D i).α → ℝ} {g h : ∀ i, (E i).α → ℝ}

theorem Match.trans (hm : Match l D E f g) (hd : Tiny l E fun i b => h i b - g i b)
    : Match l D E f h := by
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, hc.sub_trans ?_⟩
  apply Tendsto.congr _ hd.sub_symm
  intro i
  exact ((c i).avg_right _).symm

theorem Match.compare (hm : Match l D E f g) (hf : Moments l D f) (hg : Moments l E g) (n : ℕ)
    : Tendsto
      (fun i => (E i).avg (fun b => g i b ^ n) - (D i).avg (fun a => f i a ^ n))
      l (𝓝 0) := by
  obtain ⟨c, hc⟩ := hm
  have hf' : Moments l (fun i => (c i).joint) (fun i p => f i p.1) := by
    intro j
    obtain ⟨C, hC⟩ := hf j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_left (fun a => |f i a| ^ j)).trans_le hi
  have hg' : Moments l (fun i => (c i).joint) (fun i p => g i p.2) := by
    intro j
    obtain ⟨C, hC⟩ := hg j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi
    exact ((c i).avg_right (fun b => |g i b| ^ j)).trans_le hi
  apply (moments_compare hg' hf' hc.sub_symm n).congr
  intro i
  rw [(c i).avg_left (fun a => f i a ^ n), (c i).avg_right (fun b => g i b ^ n)]

theorem Match.exists_label (hm : Match l D E f g) (wpos : ∀ i b, 0 < (E i).w b)
    : ∃ h : ∀ i, (E i).α → ℝ,
      (∀ i n, ((E i).avg fun b => |h i b| ^ n) ≤ ((D i).avg fun a => |f i a| ^ n))
        ∧ Tiny l E fun i b => h i b - g i b := by
  obtain ⟨c, hc⟩ := hm
  refine
    ⟨fun i => (c i).cond (wpos i) (f i), fun i n => (c i).avg_cond_pow_le .., small_of_le ?_ hc⟩
  exact .of_forall fun i => (c i).avg_cond_dist_sq_le ..

end

/-- At each index test only the lanes contributing up to the fourth-moment cutoff.
Choosing δ³ = ε² balances the two error rates. -/
theorem match_of_score
    {ι : Type*} {l : Filter ι} {D E : ι → Deck} {f : ∀ i, (D i).α → ℝ} {g : ∀ i, (E i).α → ℝ}
    (mom : Moments l D f)
    (diag
      : Tendsto (fun i => (E i).avg (fun b => g i b ^ 2) - (D i).avg (fun a => f i a ^ 2)) l (𝓝 0))
    {err : ι → ℝ} (herr : Tendsto err l (𝓝 0))
    (bound : ∀ i (u : (D i).α → ℝ), ∃ (c : Coupling (D i) (E i)) (a : (D i).α),
      (c.joint.avg fun p => u p.1 * (f i p.1 - g i p.2)) ≤ 2 * |u a| * err i)
    : Match l D E f g := by
  let δ (i : ι) := |err i| ^ (2/3:ℝ)
  have pos (i) : 0 ≤ δ i := Real.rpow_nonneg (abs_nonneg _) _
  have lim : Tendsto δ l (𝓝 0) := by
    simpa only [abs_zero, Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using
      herr.abs.rpow_const (p := 2/3) (Or.inr (by norm_num))
  let u i x := if δ i * x ^ 2 ≤ 1 then x else 0
  choose c a h using fun i => bound i (fun s => u i (f i s))
  obtain ⟨C, hC⟩ := mom 4
  have t := (diag.const_mul 2).add (lim.mul_const (8 + 4 * C))
  rw [mul_zero, zero_mul, add_zero] at t
  refine ⟨c, small_of_le ?_ t⟩
  filter_upwards [hC] with i hi
  have test (x) : |u i x| * err i ≤ δ i := by
    apply le_of_sq_le_sq _ (pos i)
    have he : err i ^ 2 = δ i ^ 3 := by
      unfold δ
      rw [← Real.rpow_mul_natCast (abs_nonneg _)]
      norm_num [sq_abs]
    rw [mul_pow, sq_abs, he, pow_succ _ 2, mul_comm (_ ^ 2) (δ i), ← mul_assoc]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    unfold u
    split <;> first | rwa [mul_comm] | norm_num
  have tail (x y : ℝ) :
      (x-y)^2 ≤ 2 * (y^2 - x^2) + 4 * (u i x * (x-y)) + 4 * δ i * x^4 := by
    unfold u
    split
    · linarith only [sq_nonneg (x-y), mul_nonneg (pos i) ((by decide : Even 4).pow_nonneg x)]
    next h => linarith only [sq_nonneg (x+y), mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg x)]
  have hb := (c i).joint.avg_le (fun p => tail (f i p.1) (g i p.2))
  rw [avg_add, avg_add, avg_const_mul (c i).joint 2, avg_sub, avg_const_mul (c i).joint 4,
      avg_const_mul (c i).joint (4 * δ i), (c i).avg_left (fun a => f i a ^ 2),
      (c i).avg_left (fun a => f i a ^ 4), (c i).avg_right (fun b => g i b ^ 2)] at hb
  simp only [(by decide : Even 4).pow_abs] at hi
  apply hb.trans
  linarith only [h i, test (f i (a i)), mul_le_mul_of_nonneg_left hi (pos i)]

end OAI.NumberTheory.BSD.RADCOM.C05.Deck
