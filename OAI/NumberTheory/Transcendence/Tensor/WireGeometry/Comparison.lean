/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize

/-!
# Midpoint comparison directly from shifted crossing

For a midpoint o of xy, compare twice the sum of squares of xo and oz with the
sum of squares of xz and yz. If the best multiplier K exceeds one, move y a
small fraction of the way to z and use the new midpoint as a junction for x
and z. The cost of the move is controlled by √K, while the saving on the new
triangle is controlled by K. Moving x instead pays for the other crossing.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Real

variable {X : Type} [MetricSpace X]

private def Bound (X : Type) [MetricSpace X] (K : ℝ) : Prop :=
  ∀ x y o z : X, Between dist x y o (1 / 2) →
    2 * (dist x o ^ 2 + dist z o ^ 2) ≤ K * (dist x z ^ 2 + dist y z ^ 2)

private lemma coarse {x y o : X} (ho : Between dist x y o (1 / 2)) (z : X)
    (h : WireLaws (dist : Distance X)) :
    2 * (dist x o ^ 2 + dist z o ^ 2) ≤ (dist x z + dist y z) ^ 2 := by
  have a : 2 * dist x o ≤ dist x z + dist y z := by
    linarith [ho.1, dist_triangle_right x y z]
  have b := h.convex x y o z z z _ (by norm_num) ho (by simp [Between])
  rw [dist_comm o z] at b
  have b' : 2 * dist z o ≤ dist x z + dist y z := by linarith
  linarith only [pow_le_pow_left₀ (by positivity) a 2, pow_le_pow_left₀ (by positivity) b' 2]

/-- Take the best uniform bound, with a floor at one. No maximizing triangle is needed. -/
private lemma optimum (h : WireLaws (dist : Distance X)) :
    ∃ K : ℝ, Bound X K ∧ ∀ k, Bound X k → K ≤ max 1 k := by
  let S := {k : ℝ | 1 ≤ k ∧ Bound X k}
  have ne : (2 : ℝ) ∈ S := by
    refine ⟨by norm_num, fun x y o z ho => (coarse ho z h).trans ?_⟩
    nlinarith only [sq_nonneg (dist x z - dist y z)]
  have closed : IsClosed S := by
    simp only [S, Bound, ofPred_and, ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
  have lb : BddBelow S := ⟨1, fun _ hk => hk.1⟩
  refine ⟨sInf S, (closed.csInf_mem ⟨2, ne⟩ lb).2, fun k hk => csInf_le lb ?_⟩
  exact ⟨le_max_left .., fun x y o z ho => (hk x y o z ho).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩

/-- Spend the two squared tolls in any positive proportions. -/
private lemma allocate {A B S : ℝ} (ha : 0 < A) (hb : 0 < B) (hs : 0 < S)
    (h : 2 * S ≤ A ^ 2 + B ^ 2) :
    ∃ δ, -S < δ ∧ δ < S ∧ √(S + δ) ≤ A ∧ √(S - δ) ≤ B := by
  simp only [Real.sqrt_le_iff]
  have pa := sq_pos_of_pos ha
  have pb := sq_pos_of_pos hb
  by_cases a : A ^ 2 < S
  · exact ⟨A ^ 2 - S, by linarith, by linarith, ⟨ha.le, by linarith⟩, hb.le, by linarith⟩
  by_cases b : B ^ 2 < S
  · exact ⟨S - B ^ 2, by linarith, by linarith, ⟨ha.le, by linarith⟩, hb.le, by linarith⟩
  exact ⟨0, by linarith, hs, ⟨ha.le, by linarith⟩, hb.le, by linarith⟩

private def Segments (X : Type) [MetricSpace X] :=
  ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, Between dist x y z t

variable (h : WireLaws (dist : Distance X)) (g : Segments X)
include h g

/-- Move y towards z by s. The new midpoint p costs at most s·yz / 2 to reach. -/
private lemma move {K s : ℝ} (hk : Bound X K) (hp : 0 < K)
    (hs : s ∈ Icc (0 : ℝ) 1) (e : K * s = K - √K)
    {x y o : X} (ho : Between dist x y o (1 / 2)) (z : X)
    {r : ℝ} (hr : r ≤ √K * dist y z) :
    ∃ p, 4 * (dist x o * dist x p + dist z o * dist z p + r * dist p o)
      ≤ 2 * (dist x o ^ 2 + dist z o ^ 2) + K * (dist x z ^ 2 + dist y z ^ 2)
        - K * s ^ 2 * dist y z ^ 2 := by
  obtain ⟨v, hv, hv'⟩ := g y z s hs
  obtain ⟨p, q⟩ := g x v (1 / 2) (by norm_num)
  have cost := h.convex x y o x v p _ (by norm_num) ho q
  rw [dist_self, hv, dist_comm o p] at cost
  have b := hk x v p z q
  rw [hv'] at b
  refine ⟨p, ?_⟩
  linear_combination b + 4 * (mul_le_mul_of_nonneg_right hr (dist_nonneg (x := p) (y := o))) +
    4 * (mul_le_mul_of_nonneg_left cost (show 0 ≤ √K * dist y z by positivity)) +
    2 * sq_nonneg (dist x o - dist x p) + 2 * sq_nonneg (dist z o - dist z p) +
    2 * s * dist y z ^ 2 * e

omit h g in
/-- Near a violation, neither side can be arbitrarily short relative to the other. -/
private lemma side {D E b : ℝ} (hb : 0 < b)
    (bad : (1 + b) * (D ^ 2 + E ^ 2) < (D + E) ^ 2) :
    b ^ 2 * (D ^ 2 + E ^ 2) < 4 * E ^ 2 := by
  have t := mul_lt_mul_of_pos_left bad (show 0 < 2 * b by positivity)
  nlinarith only [t, sq_nonneg (b * D - 2 * E), sq_nonneg (b * E)]

private lemma midpoint_bound : Bound X 1 := by
  obtain ⟨K, hk, best⟩ := optimum h
  by_cases k : K ≤ 1
  · exact fun x y o z ho => (hk x y o z ho).trans (by gcongr)
  push Not at k
  have kp := zero_lt_one.trans k
  have root : √K < K := by nlinarith [sq_sqrt kp.le]
  -- Optimize the quadratic in the move estimate.
  let s := (K - √K) / K
  have sp : 0 < s := div_pos (by linarith) kp
  have si : s ∈ Icc (0 : ℝ) 1 :=
    ⟨sp.le, (div_le_iff₀ kp).mpr (by linarith [sqrt_nonneg K])⟩
  have se : K * s = K - √K := mul_div_cancel₀ _ kp.ne'
  let b := (K - 1) / 2
  have bp : 0 < b := by unfold b; linarith
  -- Either the triangle already has a better bound, or both moves save a fixed fraction.
  let k' := max (1 + b) (K - K * s ^ 2 * b ^ 2 / 4)
  have improve : k' < K := max_lt (by unfold b; linarith) (sub_lt_self _ (by positivity))
  suffices Bound X k' from ((max_lt k improve).not_ge (best _ this)).elim
  intro x y o z ho
  have xy : dist x y = 2 * dist x o := by linarith [ho.1]
  have yo : dist y o = dist x o := by rw [dist_comm]; linarith [ho.1, ho.2]
  let A := dist x o
  let B := dist z o
  let D := dist x z
  let E := dist y z
  let M := D ^ 2 + E ^ 2
  have mn : 0 ≤ M := by unfold M; positivity
  change 2 * (A ^ 2 + B ^ 2) ≤ k' * M
  by_contra! bad
  have low := (mul_le_mul_of_nonneg_right (le_max_left ..) mn).trans_lt bad
  have sep := low.trans_le (coarse ho z h)
  have left : b ^ 2 * M < 4 * E ^ 2 := side bp sep
  have right : b ^ 2 * M < 4 * D ^ 2 := by
    rw [show M = E ^ 2 + D ^ 2 from add_comm ..]
    exact side bp (by rw [add_comm E, add_comm (E ^ 2)]; exact sep)
  have high : (K - K * s ^ 2 * b ^ 2 / 4) * M < 2 * (A ^ 2 + B ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) mn).trans_lt bad
  have a : 0 < A := by
    by_contra! ha
    have xo := dist_eq_zero.mp (le_antisymm ha dist_nonneg)
    have yr := dist_eq_zero.mp (by rw [yo, xo, dist_self])
    subst x y
    simp only [A, M, D, E, B, dist_self, dist_comm o z] at low
    nlinarith [mul_nonneg bp.le (sq_nonneg (dist z o))]
  have c : 0 < B := by
    by_contra! hc
    have zo := dist_eq_zero.mp (le_antisymm hc dist_nonneg)
    subst z
    simp only [A, M, D, E, B, dist_self, yo] at low
    nlinarith [mul_nonneg bp.le (sq_nonneg (dist x o))]
  have pos {d : ℝ} (hd : 0 ≤ d) (p : b ^ 2 * M < 4 * d ^ 2) : 0 < √K * d :=
    mul_pos (sqrt_pos.mpr kp) (by nlinarith [mul_nonneg (sq_nonneg b) mn])
  obtain ⟨δ, hl, hr, u, v⟩ := allocate (pos dist_nonneg left) (pos dist_nonneg right)
    (show 0 < A ^ 2 + B ^ 2 by positivity) (by
      rw [mul_pow, mul_pow, sq_sqrt kp.le, ← mul_add, add_comm (E ^ 2)]
      exact hk x y o z ho)
  obtain ⟨p, hp⟩ := move h g hk kp si se ho z u
  have rev : Between dist y x o (1 / 2) := by
    rw [Between, dist_comm y x, yo, dist_comm o x]; constructor <;> linarith [ho.1]
  obtain ⟨m, hm⟩ := move h g hk kp si se rev z v
  rw [yo, add_comm (dist y z ^ 2)] at hm
  have cross := h.crossing x y z o A B δ a c hl hr p o o m
  rw [xy, yo, dist_self, dist_comm o m] at cross
  have gain {d : ℝ} (t : b ^ 2 * M < 4 * d ^ 2) :
      K * M - K * s ^ 2 * d ^ 2 < 2 * (A ^ 2 + B ^ 2) := by
    linear_combination high + K * s ^ 2 / 4 * t
  rcases le_max_iff.mp cross with l | r
  · linarith only [l, hp, gain left]
  · linarith only [r, hm, gain right]

/-- The error in comparison on a segment drops by half at each bisection. -/
private lemma bisect (z : X) (n : ℕ) :
    ∀ x y o : X, ∀ t ∈ Icc (0 : ℝ) 1, Between dist x y o t →
      dist z o ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
        t * (1 - t) * dist x y ^ 2 + dist x y ^ 2 / 2 ^ n := by
  induction n with
  | zero =>
    intro x y o t ht ho
    have d := h.convex z z z x y o t ht (by simp [Between]) ho
    rw [pow_zero, div_one]
    have a := sub_nonneg.mpr ht.2
    have ht0 := ht.1
    have b : t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    linear_combination pow_le_pow_left₀ dist_nonneg d 2 +
      t * (1 - t) * sq_nonneg (dist z x - dist z y) +
      (mul_le_mul_of_nonneg_right b (sq_nonneg (dist x y)))
  | succ n ih =>
    suffices first : ∀ x y o : X, ∀ t ∈ Icc (0 : ℝ) (1 / 2), Between dist x y o t →
        dist z o ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
          t * (1 - t) * dist x y ^ 2 + dist x y ^ 2 / 2 ^ (n + 1) by
      intro x y o t ht ho
      rcases le_total t (1 / 2) with a | a
      · exact first x y o t ⟨ht.1, a⟩ ho
      have rev : Between dist y x o (1 - t) := by
        rw [Between, dist_comm y x, dist_comm y o, dist_comm o x, sub_sub_cancel]
        exact ⟨ho.2, ho.1⟩
      have e := first y x o (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith⟩ rev
      rw [dist_comm y x, sub_sub_cancel] at e
      linear_combination e
    intro x y o t ht ho
    have ht' : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨v, hv⟩ := g x y _ ht'
    obtain ⟨m, hm⟩ := g x v (1 / 2) (by norm_num)
    have between : Between dist x y m t := by
      constructor <;>
        linarith only [hm.1, hm.2, hv.1, hv.2, dist_triangle x m y, dist_triangle m v y]
    have mo : m = o := dist_le_zero.mp (by
      simpa using h.convex x y m x y o _ ⟨ht.1, by linarith [ht.1, ht.2]⟩ between ho)
    subst m
    have mid := midpoint_bound h g x v o z hm
    rw [dist_comm x z, dist_comm v z, ho.1] at mid
    have step := ih x y v _ ht' hv
    rw [pow_succ]
    linear_combination mid / 2 + step / 2

omit h g in
public theorem Family.cat (F : Family) {I : Type} [Fintype I] [Nonempty I]
    {d : Distance I} {x y o : I} (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I)
    : d o z ^ 2 ≤ (1 - t) * d x z ^ 2 + t * d y z ^ 2 - t * (1 - t) * d x y ^ 2 := by
  obtain ⟨Y, _, p, hY, hp, seg⟩ := F.realize hd
  have r : Between dist (p x) (p y) (p o) t := by
    simp only [Between, hp]
    exact ho
  have err := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have lim := (err.const_div_atTop (d x y ^ 2)).const_add
    ((1 - t) * d x z ^ 2 + t * d y z ^ 2 - t * (1 - t) * d x y ^ 2)
  rw [add_zero] at lim
  refine ge_of_tendsto lim (Filter.Eventually.of_forall fun n => ?_)
  have v := bisect hY.laws seg (p z) n (p x) (p y) (p o) t ht r
  rwa [dist_comm (p z) (p o), dist_comm (p z) (p x), dist_comm (p z) (p y), hp, hp, hp, hp] at v

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
