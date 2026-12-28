/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize
import OAI.NumberTheory.BSD.RADCOM.Midpoint

/-!
# Midpoint comparison directly from shifted crossing

For a midpoint o of xy, bound twice the sum of squares of xo and oz by
D² + E² + 2qDE, where D = xz and E = yz. Busemann convexity gives q = 1.
Moving either endpoint towards z shortens the mixed term by the same amount.
The shifted crossing then improves any positive q, so the best q is zero.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Real

variable {X : Type} [MetricSpace X]

private def Bound (X : Type) [MetricSpace X] (q : ℝ) : Prop :=
  ∀ x y o z : X, Between dist x y o (1 / 2) →
    2 * (dist x o ^ 2 + dist z o ^ 2) ≤
      dist x z ^ 2 + dist y z ^ 2 + 2 * q * (dist x z * dist y z)

private lemma coarse (h : WireLaws (dist : Distance X)) : Bound X 1 := by
  intro x y o z ho
  have a : 2 * dist x o ≤ dist x z + dist y z := by
    linarith [ho.1, dist_triangle_right x y z]
  have b := h.convex x y o z z z _ (by norm_num) ho (by simp [Between])
  rw [dist_comm o z] at b
  have b' : 2 * dist z o ≤ dist x z + dist y z := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) a 2, pow_le_pow_left₀ (by positivity) b' 2]

private def Segments (X : Type) [MetricSpace X] :=
  ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, Between dist x y z t

variable (h : WireLaws (dist : Distance X)) (g : Segments X)
include h g

/-- Moving y a fraction s towards z moves the midpoint by at most sE/2.
The first term of the toll uses the saving on E², leaving a quarter of
the saving on 2qDE to improve the bound. -/
private lemma move {q s : ℝ} (hk : Bound X q) (hs : s ∈ Icc (0 : ℝ) 1)
    {x y o : X} (ho : Between dist x y o (1 / 2)) (z : X)
    {r : ℝ} (hr : √r ≤ (1 - s / 2) * dist y z + 3 * q / 4 * dist x z) :
    ∃ p, 4 * (dist x o * dist x p + dist z o * dist z p + √r * dist p o)
      ≤ 2 * (dist x o ^ 2 + dist z o ^ 2) + (dist x z ^ 2 + dist y z ^ 2 +
        2 * (q * (1 - s / 4)) * (dist x z * dist y z)) := by
  obtain ⟨v, hv, hv'⟩ := g y z s hs
  obtain ⟨p, hm⟩ := g x v (1 / 2) (by norm_num)
  have cost := h.convex x y o x v p _ (by norm_num) ho hm
  rw [dist_self, hv, dist_comm o p] at cost
  have b := hk x v p z hm
  rw [hv'] at b
  have hs₀ := hs.1
  refine ⟨p, ?_⟩
  linear_combination b + 4 * √r * cost + 2 * s * dist y z * hr +
    2 * sq_nonneg (dist x o - dist x p) + 2 * sq_nonneg (dist z o - dist z p)

private lemma midpoint_bound : Bound X 0 := by
  let S := {q : ℝ | 0 ≤ q ∧ Bound X q}
  have closed : IsClosed S := by
    simp only [S, Bound, ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
  have init : (1 : ℝ) ∈ S := ⟨zero_le_one, coarse h⟩
  have lb : BddBelow S := ⟨0, fun _ hk => hk.1⟩
  let q := sInf S
  obtain ⟨hq, hk⟩ : 0 ≤ q ∧ Bound X q := closed.csInf_mem ⟨1, init⟩ lb
  rcases hq.eq_or_lt with eq | pos
  · rwa [eq]
  have top : q ≤ 1 := csInf_le lb init
  let s := q ^ 2 / 2
  have sp : 0 < s := by unfold s; positivity
  have small : s ≤ 1 / 2 := by unfold s; nlinarith
  have si : s ∈ Icc (0 : ℝ) 1 := ⟨sp.le, by linarith⟩
  let q' := q * (1 - s / 4)
  have nonneg : 0 ≤ q' := mul_nonneg pos.le (by linarith)
  have improve : q' < q := mul_lt_of_lt_one_right pos (by linarith)
  suffices Bound X q' from (improve.not_ge (csInf_le lb (show q' ∈ S from ⟨nonneg, this⟩))).elim
  intro x y o z ho
  have xy : dist x y = 2 * dist x o := by linarith [ho.1]
  have yo : dist y o = dist x o := by rw [dist_comm]; linarith [ho.1, ho.2]
  let A := dist x o
  let B := dist z o
  let D := dist x z
  let E := dist y z
  change 2 * (A ^ 2 + B ^ 2) ≤ D ^ 2 + E ^ 2 + 2 * q' * (D * E)
  by_contra! bad
  have low : D ^ 2 + E ^ 2 < 2 * (A ^ 2 + B ^ 2) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) bad
  -- Both sides are at least |A - B|, so a violation forces both weights positive.
  have ab : 0 < A * B := by
    have side_sq (u : X) := sq_le_sq.mpr ((abs_dist_sub_le u z o).trans (le_abs_self _))
    have bound := add_le_add (side_sq x) (side_sq y)
    rw [yo] at bound
    change (A - B) ^ 2 + (A - B) ^ 2 ≤ D ^ 2 + E ^ 2 at bound
    nlinarith only [bound, low]
  -- Split the squared tolls so each move can pay its own junction cost.
  let shift (d e : ℝ) := (1 - 2 * s) * (e ^ 2 - d ^ 2) / 2
  have pay {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
      (lo : d ^ 2 + e ^ 2 < 2 * (A ^ 2 + B ^ 2))
      (hi : 2 * (A ^ 2 + B ^ 2) ≤ d ^ 2 + e ^ 2 + 2 * q * (d * e)) :
      -(A ^ 2 + B ^ 2) < shift d e ∧
        √(A ^ 2 + B ^ 2 + shift d e) ≤ (1 - s / 2) * e + 3 * q / 4 * d := by
    unfold shift
    have h₀ := sub_nonneg.mpr si.2
    constructor
    · linear_combination lo / 2 + s * sq_nonneg d + (1 - s) * sq_nonneg e
    have h₁ : 0 ≤ 1 - s / 2 := by linarith
    have h₂ : 0 ≤ 1 / 2 - 3 * s / 4 := by linarith
    have hs : s = q ^ 2 / 2 := rfl
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linear_combination hi / 2 + sq_nonneg (s * e) / 4 + sq_nonneg (q * d) / 16 +
      (1 / 2 - 3 * s / 4) * q * d * he + d ^ 2 * hs
  obtain ⟨hl, u⟩ := pay (d := D) (e := E) dist_nonneg dist_nonneg low (hk x y o z ho)
  obtain ⟨hr, v⟩ := pay (d := E) (e := D) dist_nonneg dist_nonneg
    (by rwa [add_comm]) (by rw [add_comm (E ^ 2), mul_comm E D]; exact hk x y o z ho)
  have flip : shift E D = -shift D E := by unfold shift; ring
  rw [flip, neg_lt_neg_iff] at hr
  rw [flip, ← sub_eq_add_neg] at v
  obtain ⟨p, hp⟩ := move h g hk si ho z u
  have rev : Between dist y x o (1 / 2) := by
    rw [Between, dist_comm y x, yo, dist_comm o x]; constructor <;> linarith [ho.1]
  obtain ⟨m, hm⟩ := move h g hk si rev z v
  rw [yo, add_comm (dist y z ^ 2), mul_comm (dist y z) (dist x z)] at hm
  have cross := h.crossing x y z o A B (shift D E) (pos_of_mul_pos_left ab dist_nonneg)
    (pos_of_mul_pos_right ab dist_nonneg) hl hr p o o m
  rw [xy, yo, dist_self, dist_comm o m] at cross
  unfold q' at bad
  rcases le_max_iff.mp cross with l | r
  · linarith only [l, hp, bad]
  · linarith only [r, hm, bad]

/-- A uniform comparison error can be halved by using a midpoint on the same segment. -/
private lemma comparison (z : X) {x y o : X} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ho : Between dist x y o t) :
    dist z o ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  let bound (r : ℝ) := ∀ a b p : X, ∀ s ∈ Icc (0 : ℝ) 1, Between dist a b p s →
    dist z p ^ 2 ≤ (1 - s) * dist z a ^ 2 + s * dist z b ^ 2 -
      s * (1 - s) * dist a b ^ 2 + r * dist a b ^ 2
  have base : bound 1 := by
    intro a b p s hs hp
    have d := h.convex z z z a b p s hs (by simp [Between]) hp
    have hs₀ := hs.1
    have hs₁ := sub_nonneg.mpr hs.2
    have u : s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (s - 1)]
    linear_combination pow_le_pow_left₀ dist_nonneg d 2 +
      s * (1 - s) * sq_nonneg (dist z a - dist z b) +
      mul_le_mul_of_nonneg_right u (sq_nonneg (dist a b))
  have halve (r : ℝ) (hr : bound r) : bound (r / 2) := by
    intro a b p s hs hp
    wlog hs_half : s ≤ 1 / 2 generalizing a b s
    · have rev : Between dist b a p (1 - s) := by
        rw [Between, dist_comm b a, dist_comm b p, dist_comm p a, sub_sub_cancel]
        exact ⟨hp.2, hp.1⟩
      have e := this b a (1 - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩ rev (by linarith)
      rw [dist_comm b a, sub_sub_cancel] at e
      linear_combination e
    -- The midpoint between a and the point at time 2s is p by uniqueness.
    have hs' : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    obtain ⟨v, hv⟩ := g a b _ hs'
    obtain ⟨m, hm⟩ := g a v (1 / 2) (by norm_num)
    have between : Between dist a b m s := by
      constructor <;>
        linarith only [hm.1, hm.2, hv.1, hv.2, dist_triangle a m b, dist_triangle m v b]
    have mp : m = p := dist_le_zero.mp (by simpa using h.convex a b m a b p _ hs between hp)
    subst m
    have mid := midpoint_bound h g a v p z hm
    rw [dist_comm a z, dist_comm v z, hp.1] at mid
    linear_combination mid / 2 + hr a b v _ hs' hv / 2
  refine sub_nonpos.mp (BSD.RADCOM.nonpos_of_halving base halve (b := dist x y ^ 2) ?_)
  exact fun _ hr => sub_le_iff_le_add'.mpr (hr x y o t ht ho)

omit h g in
public theorem Family.cat (F : Family) {I : Type} [Fintype I] [Nonempty I]
    {d : Distance I} {x y o : I} (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I)
    : d o z ^ 2 ≤ (1 - t) * d x z ^ 2 + t * d y z ^ 2 - t * (1 - t) * d x y ^ 2 := by
  obtain ⟨Y, _, p, hY, hp, seg⟩ := F.realize hd
  have r : Between dist (p x) (p y) (p o) t := by simpa only [Between, hp] using ho
  have v := comparison hY.laws seg (p z) ht r
  rwa [dist_comm (p z) (p o), dist_comm (p z) (p x), dist_comm (p z) (p y), hp, hp, hp, hp] at v

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
