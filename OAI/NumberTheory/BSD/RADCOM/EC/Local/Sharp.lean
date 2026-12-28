/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Error
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Mono
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Circle
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Height
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta

/-!
# Sharp monomial estimates

A bound on the size of a section of `n • theta` bounds its monomial coordinates.
Fourier extraction on x circles of large radius near infinity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG Filter Topology Real
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve) {r : RP} {n : ℕ} {s : (E.X KB).Fn}

/-- The values at `P` and `-P` separate the monomials without `y` from those with `y`. -/
private theorem parity (hs : s ∈ (n • E.theta KB).sects) {P : E.Point KB} (hP : P ≠ 0) (i : Pole n)
    : 2 * (∑ k with yp k.val = yp i.val, (E.monoFrame n).coord s k * P.x ^ xp k.val) * P.y ^ yp i.val
      = @s (LR.self KB) P.toProj + (-1) ^ yp i.val * @s (LR.self KB) (-P).toProj := by
  rw [← E.monoFrame_coord_eval hs hP, ← E.monoFrame_coord_eval hs (neg_ne_zero.mpr hP),
    Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Point.x_neg, Point.y_neg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (yp_le i.val) with h | h
    <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (yp_le k.val) with h' | h'
    <;> rw [h, h'] <;> norm_num <;> ring

/-- The coordinate estimate from the circle `|x| = t⁻²`, where `|y|` is about `t⁻³`. -/
private theorem coord_circle
    (v : Abs r) (hs : s ∈ (n • E.theta KB).sects)
    {t : ℝ} (ht : 0 < t) (tv : ∃ a, v.abs a = t)
    {A Y : ℝ} (hY : 1 ≤ Y)
    (hy : ∀ P : E.Point KB, v.abs P.x * t ^ 2 = 1 → 1 ≤ (v.abs P.y * t ^ 3) * Y)
    (h : ∀ P : E.Point KB, v.abs P.x * t ^ 2 = 1 → v.abs (@s (LR.self KB) P.toProj) * t ^ n ≤ A)
    (i : Pole n)
    : v.abs ((E.monoFrame n).coord s i) * t ^ (n - i.val) ≤ (archLoss r 2 * A / v.abs 2) * Y := by
  obtain ⟨a, ha⟩ := tv
  let c := (E.monoFrame n).coord s
  let x := (a ^ 2)⁻¹
  have xabs : v.abs x * t ^ 2 = 1 := by rw [map_inv₀, map_pow, ha, inv_mul_cancel₀ (by positivity)]
  let T := t ^ (2 * xp i.val + (n - i.val))
  have hT : T * t ^ (3 * yp i.val) = t ^ n := by
    rw [← pow_add]
    congr 1
    have := xp_yp i.ne_one
    have := i.le
    omega
  have eq : v.abs (c i) * t ^ (n - i.val) = v.abs (c i * x ^ xp i.val) * T := by
    rw [map_mul, map_pow, mul_assoc]
    congr 1
    unfold T
    rw [pow_add, pow_mul, ← mul_assoc, ← mul_pow, xabs, one_pow, one_mul]
  have tpos : 0 < T := pow_pos ht _
  rw [eq, ← le_div_iff₀ tpos]
  refine v.cauchy {k | yp k.val = yp i.val} (fun k : Pole n => xp k.val) c ?_ x ?_ (by simp)
  · intro k hk l hl hkl
    exact Pole.xp_yp_injective n (Prod.ext hkl (by simp_all))
  intro z hz
  obtain ⟨P, pne, rfl⟩ := E.affine_exists z
  let S := ∑ k with yp k.val = yp i.val, c k * P.x ^ xp k.val
  have xP : v.abs P.x * t ^ 2 = 1 := by rw [hz, xabs]
  have yP : 1 ≤ (v.abs P.y ^ yp i.val * t ^ (3 * yp i.val)) * Y := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (yp_le i.val) with hi | hi
    · simpa [hi]
    · simpa [hi] using hy P xP
  have pair : v.abs (2 * S * P.y ^ yp i.val) * t ^ n ≤ archLoss r 2 * A := by
    rw [E.parity hs pne i]
    refine (mul_le_mul_of_nonneg_right (v.add_le ..) (by positivity)).trans ?_
    rw [mul_assoc, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow, one_mul,
      max_mul_of_nonneg _ _ (by positivity)]
    exact mul_le_mul_of_nonneg_left (max_le (h P xP) (h (-P) (by simpa)))
      (archLoss_nonneg _ (by norm_num))
  rw [le_div_iff₀ tpos, div_mul_eq_mul_div, le_div_iff₀ (v.abs.pos (by norm_num))]
  calc
    _ ≤ v.abs S * T * v.abs 2 * ((v.abs P.y ^ yp i.val * t ^ (3 * yp i.val)) * Y) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg (v.abs.nonneg _) tpos.le) (v.abs.nonneg _)) yP
    _ = v.abs (2 * S * P.y ^ yp i.val) * t ^ n * Y := by
      rw [map_mul, map_mul, map_pow, ← hT]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right pair (by positivity)

/-- Sharp finite-place monomial coefficient estimate. -/
public theorem monoFrame_fin
    {p : Nat.Primes} (v : Abs (some p))
    {B : ℝ}
    (hs : s ∈ (n • E.theta KB).sects) (h : ∀ P, (n • E.theta KB).size v s P ≤ B) (i : Pole n)
    : v.abs ((E.monoFrame n).coord s i) ≤ B / v.abs 2 := by
  let P₀ := v.abs p.val
  have hp : 0 < P₀ := v.abs.pos (by exact_mod_cast p.prop.ne_zero)
  have hp' : P₀ < 1 := by
    unfold P₀
    rw [v.abs_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  let t (m : ℕ) := P₀ ^ ((m : ℝ)⁻¹)
  have lim : Tendsto t atTop (𝓝 1) := by
    simpa using
      (tendsto_const_nhds (x := P₀)).rpow (tendsto_natCast_atTop_atTop.inv_tendsto_atTop (𝕜 := ℝ))
        (.inl hp.ne')
  suffices h' : v.abs ((E.monoFrame n).coord s i) * (1 : ℝ) ^ (n - i.val) ≤ B / v.abs 2 by
    simpa using h'
  apply le_of_tendsto ((lim.pow _).const_mul _)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have tm : 0 < t m := rpow_pos_of_pos hp _
  have tm' : t m < 1 := rpow_lt_one hp.le hp' (by positivity)
  have tv : ∃ a, v.abs a = t m := by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p.val : KB) hm
    refine ⟨a, ?_⟩
    unfold t P₀
    rw [← ha, map_pow, pow_rpow_inv_natCast (v.abs.nonneg _) hm.ne']
  simpa only [archLoss_some, one_mul, mul_one] using
    E.coord_circle v hs tm tv le_rfl
      (fun P hx => by rw [(E.fin_circle v tm tm' hx).2, mul_one])
      (fun P hx => by rw [← (E.fin_circle v tm tm' hx).1, ← size_nsmul_theta]; exact h _) i

private theorem optimize
    {q : ℚ} (hq : 0 < q) (hq' : (q : ℝ) ≤ 1)
    {D : ℝ} (hD : 0 ≤ D)
    {n j : ℕ} (hj : j ≤ n)
    {A B H K : ℝ} (hB : 0 ≤ B) (hK : 0 < n → K ≤ D * n)
    (h : ∀ t : ℚ, (0 : ℝ) < t → (t : ℝ) ≤ q → A * (t : ℝ) ^ j ≤ B * exp (H + K * t))
    : A ≤ B * exp (H + (1 + D - log q) * jetErr n j) := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq
  rcases Nat.eq_zero_or_pos j with rfl | jp
  · have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have bd : A ≤ B * exp (H + K * 0) := by
      apply ge_of_tendsto (((lim.const_mul _).const_add _).rexp.const_mul _)
      filter_upwards [lim.eventually (ge_mem_nhds q0)] with m hm
      simpa using h (1 / (m + 1)) (by push_cast; positivity) (by simpa using hm)
    simpa using bd
  have hn : 0 < n := jp.trans_le hj
  let t := q * j / n
  have t0 : (0 : ℝ) < t := by unfold t; positivity
  have tq : (t : ℝ) ≤ q := by
    unfold t
    push_cast
    rw [div_le_iff₀ (by positivity)]
    gcongr
  have lt : log t = log q - log ((n : ℝ) / j) := by
    unfold t
    push_cast
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity)]
    ring
  apply le_of_mul_le_mul_right ?_ (pow_pos t0 j)
  refine (h t t0 tq).trans ?_
  conv_rhs => rhs; rw [← exp_log t0, ← exp_nat_mul]
  rw [lt, mul_assoc B, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [exp_le_exp]
  have bound : K * t ≤ D * j := by
    calc
      _ ≤ D * n * t := mul_le_mul_of_nonneg_right (hK hn) t0.le
      _ = D * j * q := by unfold t; push_cast; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hq'
  have lq := log_nonpos q0.le hq'
  have e :=
    mul_le_mul_of_nonneg_left (jetErr_lower (by positivity) (show (j : ℝ) ≤ n by exact_mod_cast hj))
      (show 0 ≤ D - log q by linarith)
  unfold jetErr at *
  linarith

private theorem recenter
    (x a : Pt) {R c n : ℝ} (hx : ‖x‖ ≤ R) (hc : c ∈ Set.Icc (0 : ℝ) 1) (hn : 0 ≤ n)
    : -c * n * dist x a ^ 2 ≤ -c * n * dist 0 a ^ 2 + R * n := by
  have h0 : dist 0 a ≤ 1 / 2 := by rw [dist_zero_left]; exact a.norm_le
  have h1 : dist x a ≤ 1 / 2 := by rw [dist_eq_norm]; exact Pt.norm_le _
  have h2 := dist_triangle 0 x a
  rw [dist_zero_left x] at h2
  have hr := (norm_nonneg _).trans hx
  have hd : dist 0 a ^ 2 - dist x a ^ 2 ≤ R := by
    rw [sq_sub_sq]
    calc
      _ ≤ (dist 0 a + dist x a) * R := by gcongr; linarith
      _ ≤ _ := mul_le_of_le_one_left hr (by linarith)
  have he : (dist 0 a ^ 2 - dist x a ^ 2) * (c * n) ≤ R * n :=
    mul_le_mul hd (mul_le_of_le_one_left hn hc.2) (mul_nonneg hc.1 hn) hr
  linarith only [he]

/-- Sharp infinite-place monomial coefficient estimate. -/
public theorem monoFrame_arch
    : ∃ C : ℝ,
      0 ≤ C
        ∧ ∀ {σ : Emb KB none} {a : Pt} {c : ℝ},
          0 ≤ c → c ≤ 1
            → ∀ {n : ℕ} {s : (E.X KB).Fn},
              s ∈ (n • E.theta KB).sects
                → ∀ {B : ℝ},
                  (∀ P : E.Point KB,
                      (n • E.theta KB).size σ.av s P.toProj
                        ≤ B * Real.exp (-c * n * dist (E.arch σ P) a ^ 2))
                    → ∀ (i : Pole n),
                      σ.av.abs ((E.monoFrame n).coord s i)
                        ≤ B * Real.exp
                          (-c * n * dist 0 a ^ 2 + C * jetErr n (n - i.val : ℕ)) := by
  obtain ⟨G, g, hg⟩ := E.arch_green_circle
  obtain ⟨Y, y, hy⟩ := E.arch_y_circle
  obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hg.and hy)
  obtain ⟨q, q0, hq⟩ := exists_rat_btwn (lt_min hr (show (0 : ℝ) < 1 by norm_num))
  let D := (E.geo.Cgeo : ℝ) ^ 2 + G
  have d : 0 ≤ D := add_nonneg (sq_nonneg _) g
  have q1 := (lt_min_iff.mp hq).2.le
  refine ⟨1 + (D + Y) - log q, by linarith [log_nonpos q0.le q1], ?_⟩
  intro σ a c hc hc' n s hs B hb i
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((Line.size_nonneg ..).trans (hb 0)) (exp_pos _)
  let H := -c * n * dist 0 a ^ 2
  apply optimize (K := D * n + Y) (by exact_mod_cast q0) q1 (add_nonneg d y) (Nat.sub_le ..) hB
  · intro hn
    rw [add_mul D Y]
    exact add_le_add le_rfl (le_mul_of_one_le_right y (Nat.one_le_cast.mpr hn))
  intro t ht htq
  obtain ⟨hgreen, hy⟩ :=
    h (show (t : ℝ) ∈ Set.Ioo (0 : ℝ) r from ⟨ht, htq.trans_lt (lt_min_iff.mp hq).1⟩)
  have tv : ∃ x, σ.av.abs x = (t : ℝ) := ⟨t, by rw [σ.av.rat_none, abs_of_pos ht]⟩
  have bd (P : E.Point KB) (hx : σ.av.abs P.x * (t : ℝ) ^ 2 = 1)
      : σ.av.abs (@s (LR.self KB) P.toProj) * (t : ℝ) ^ n ≤ B * exp (H + D * n * t) := by
    calc
      _ ≤ σ.av.abs (@s (LR.self KB) P.toProj) * (E.greenV σ.av P * exp (G * t)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (hgreen σ P hx) n) (σ.av.abs.nonneg _)
      _ ≤ B * exp (-c * n * dist (E.arch σ P) a ^ 2) * exp (n * (G * t)) := by
        rw [mul_pow, ← mul_assoc, ← exp_nat_mul, ← size_nsmul_theta]
        exact mul_le_mul_of_nonneg_right (hb P) (exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB
        have shift := recenter _ a (E.arch_circle σ ht.le hx) ⟨hc, hc'⟩ (Nat.cast_nonneg n)
        unfold H D
        linarith only [shift]
  refine (E.coord_circle σ.av hs ht tv (one_le_exp_iff.mpr (by positivity)) (hy σ) bd i).trans ?_
  have two : σ.av.abs 2 = 2 := by simpa using σ.av.nat_none 2
  rw [archLoss_none, two, mul_div_cancel_left₀ _ (by norm_num), mul_assoc, ← exp_add,
    add_assoc, ← add_mul]

/-- The infinite-place estimate without a Gaussian weight. -/
public theorem monoFrame_inf
    : ∃ C : ℝ,
      0 ≤ C
        ∧ ∀ {v : Abs none} {B : ℝ} {n : ℕ} {s : (E.X KB).Fn},
          s ∈ (n • E.theta KB).sects → (∀ P, (n • E.theta KB).size v s P ≤ B)
            → ∀ (i : Pole n), v.abs ((E.monoFrame n).coord s i) ≤ B * Real.exp (C * n) := by
  obtain ⟨C, hC, h⟩ := E.monoFrame_arch
  refine ⟨C, hC, ?_⟩
  intro v B n s hs hb i
  obtain ⟨σ, rfl⟩ := Emb.av_surjective v
  refine (h (a := 0) le_rfl zero_le_one hs (B := B) (fun P => ?_) i).trans ?_
  · simpa using hb P.toProj
  · apply mul_le_mul_of_nonneg_left _ ((Line.size_nonneg ..).trans (hb 0))
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    apply exp_le_exp.mpr
    simpa using
      mul_le_mul_of_nonneg_left (jetErr_upper (Nat.cast_nonneg (n - i.val)) (Nat.cast_pos.mpr hn))
        hC

end OAI.NumberTheory.BSD.RADCOM.Curve
