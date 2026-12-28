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
  -- Continuous induction from 1 down to 0 needs only a strict improvement
  -- at each admissible positive coefficient.
  have closed : IsClosed {q : ℝ | Bound X q} := by
    simp only [Bound, ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
  refine (closed.inter isClosed_Icc).mem_of_ge_of_forall_exists_lt (coarse h) zero_le_one ?_
  rintro q ⟨hk, pos, top⟩
  change Bound X q at hk
  let s := q ^ 2 / 2
  have sp : 0 < s := by
    unfold s
    positivity
  have small : s ≤ 1 / 2 := by
    unfold s
    nlinarith
  have si : s ∈ Icc (0 : ℝ) 1 := ⟨sp.le, by linarith⟩
  let q' := q * (1 - s / 4)
  have nonneg : 0 ≤ q' := mul_nonneg pos.le (by linarith)
  have improve : q' < q := mul_lt_of_lt_one_right pos (by linarith)
  refine ⟨q', ?_, nonneg, improve⟩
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

/-- Fix the point o and its parameter t. Replacing the endpoints by the
midpoints of ao and ob preserves t and divides the squared length by four.
The two midpoint inequalities then halve the comparison error coefficient. -/
private lemma comparison (z : X) {x y o : X} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ho : Between dist x y o t) :
    dist o z ^ 2 ≤ (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  let bound (r : ℝ) := ∀ a b : X, Between dist a b o t →
    dist o z ^ 2 ≤ (1 - t) * dist a z ^ 2 + t * dist b z ^ 2 -
      t * (1 - t) * dist a b ^ 2 + r * dist a b ^ 2
  have base : bound (t * (1 - t)) := by
    intro a b hp
    have d := h.convex a b o z z z t ht hp (by simp [Between])
    linear_combination pow_le_pow_left₀ dist_nonneg d 2 +
      t * (1 - t) * sq_nonneg (dist a z - dist b z)
  have halve (r : ℝ) (hr : bound r) : bound (r / 2) := by
    intro a b hp
    obtain ⟨u, hu⟩ := g a o (1 / 2) (by norm_num)
    obtain ⟨v, hv⟩ := g o b (1 / 2) (by norm_num)
    have len : dist u v = dist a b / 2 := by
      linarith only [hp.1, hp.2, hu.1, hu.2, hv.1, hv.2,
        dist_triangle u o v, dist_triangle a u b, dist_triangle u v b]
    have between : Between dist u v o t := by
      rw [Between, len, hu.2, hv.1, hp.1, hp.2]
      constructor
      · ring
      · ring
    have innerBound := hr u v between
    rw [len] at innerBound
    have left := midpoint_bound h g a o u z hu
    have right := midpoint_bound h g o b v z hv
    rw [dist_comm z u, hu.1, hp.1] at left
    rw [dist_comm z v, hv.1, hp.2] at right
    linear_combination 2 * innerBound + (1 - t) * left + t * right
  refine sub_nonpos.mp (BSD.RADCOM.nonpos_of_halving base halve (b := dist x y ^ 2) ?_)
  exact fun _ hr => sub_le_iff_le_add'.mpr (hr x y ho)

omit h g in
public theorem Family.cat (F : Family) {I : Type} [Fintype I] [Nonempty I]
    {d : Distance I} {x y o : I} (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I)
    : d o z ^ 2 ≤ (1 - t) * d x z ^ 2 + t * d y z ^ 2 - t * (1 - t) * d x y ^ 2 := by
  obtain ⟨Y, _, p, hY, hp, seg⟩ := F.realize hd
  have r : Between dist (p x) (p y) (p o) t := by simpa only [Between, hp] using ho
  simpa only [hp] using comparison hY.laws seg (p z) ht r

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
