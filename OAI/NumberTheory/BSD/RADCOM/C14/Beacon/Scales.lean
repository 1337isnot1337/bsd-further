/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C14.Param

/-!
# Numerical estimates for the archimedean separating cut

Use two copies of the large parameter: a fixed one q chosen sufficiently
large relative to the literal constants, then the outer parameter p
running through `OAI.NumberTheory.ShaFiniteness.large`. In particular the inner dyadic sensitivity
argument can start at q-dependent depth and run up to p.D uniformly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.ShaFiniteness Filter Real

/-- Bin count per coordinate. -/
def H (q : Param) : ℕ := q.r ^ q.t

/-- Starting grid denominator and also sensitivity digit count. -/
def B (q : Param) : ℕ := H q * q.r

/-- Grid denominator at step j. -/
def N (q : Param) (j : ℕ) : ℕ := B q * 2 ^ j

/-- Detection packet width. -/
def f (q : Param) : ℕ := B q ^ 16

def h₀ (q : Param) : ℚ := 1 / f q

/-- Standard deviation divisor for all Gaussian inputs. The full reading
at grid B has standard deviation 10⁻⁸ after division. -/
def β (q : Param) : ℝ := 1e8 * √(log ((B q : ℝ)^2))

variable (q : Param)

instance : NeZero (H q) := by unfold H; infer_instance
instance : NeZero (B q) := by unfold B; infer_instance
instance (j : ℕ) : NeZero (N q j) := by unfold N; infer_instance
instance : NeZero (f q) := by unfold f; infer_instance

def initialExp (q : Param) : ℕ := q.t * q.t + q.t

lemma B_dyadic : B q = 2 ^ initialExp q := by rw [B, H, q.r_eq, initialExp, pow_add, pow_mul]
lemma N_dyadic (j : ℕ) : N q j = 2 ^ (initialExp q + j) := by rw [N, B_dyadic, pow_add]

lemma N_zero : N q 0 = B q := by simp [N]
lemma N_succ (j : ℕ) : N q (j+1) = 2 * N q j := by simp [N, pow_succ]; ring

lemma H_dvd_B : H q ∣ B q := dvd_mul_right ..
lemma B_dvd_N (j) : B q ∣ N q j := dvd_mul_right ..

lemma h₀_real : (h₀ q : ℝ) = 1 / f q := by unfold h₀; push_cast; rfl

/-! ### Sizes of the grid parameters

Since `q.t ≥ 10 ^ 100`, `X = 2 ^ t` exceeds `t` and hence `10 ^ 100`.
Then `H = X ^ t`, `B = X ^ (t + 1)` and `f = B ^ 16`. -/

lemma H_real : (H q : ℝ) = q.X ^ q.t := by simp [H, Param.X]

lemma B_real : (B q : ℝ) = q.X ^ (q.t + 1) := by simp [B, H, Param.X, pow_succ]

lemma f_real : (f q : ℝ) = (B q : ℝ) ^ 16 := by simp [f]

/-- `t < 2 ^ t = X`. -/
lemma t_lt_X : (q.t : ℝ) < q.X := by
  rw [Param.X_eq]; exact_mod_cast Nat.lt_two_pow_self

lemma X_ge : (10 : ℝ) ^ 100 ≤ q.X :=
  le_trans (by exact_mod_cast q.t_ge) (t_lt_X q).le

lemma half_le_log_X : 1 / 2 ≤ log q.X := by
  have := q.L_large
  unfold Param.L Param.h at this
  linarith

lemma log_B_sq : log ((B q : ℝ) ^ 2) = 2 * (q.t + 1) * log q.X := by
  rw [B_real, ← pow_mul, Real.log_pow]; push_cast; ring

lemma log_B_sq_pos : 0 < log ((B q : ℝ) ^ 2) := by
  rw [log_B_sq]; exact mul_pos (by positivity) (by linarith [half_le_log_X q])

/-- `√√u ≤ v` as soon as `u ≤ v ^ 4`. -/
lemma sqrt_sqrt_le {u v : ℝ} (hv : 0 ≤ v) (h : u ≤ v ^ 4) : √√u ≤ v := by
  rw [Real.sqrt_le_left hv, Real.sqrt_le_left (by positivity), ← pow_mul]
  exact h

/-- `f = B ^ 16 ≥ B ≥ X ≥ 10 ^ 100`, so `h₀ = 1 / f ≤ 10 ^ -100`. -/
lemma h₀_bounds : 0 < (h₀ q : ℝ) ∧ (h₀ q : ℝ) < 0.01 := by
  have hB : q.X ≤ B q := by
    rw [B_real]
    exact le_self_pow₀ q.one_lt_X.le (by omega)
  have hf : (B q : ℝ) ≤ f q := by
    rw [f_real]; exact le_self_pow₀ (q.one_lt_X.le.trans hB) (by norm_num)
  have hX := X_ge q
  rw [h₀_real]
  exact ⟨div_pos one_pos (by linarith), by rw [div_lt_iff₀ (by linarith)]; linarith⟩

/-- `log (B ^ 2) = 2 * (t + 1) * log X ≥ t ≥ 10 ^ 100` since `log X ≥ 1 / 2`,
so `β ≥ 10 ^ 8 * 10 ^ 50`. -/
lemma β_lower : 1e40 ≤ β q := by
  have ht : (10 : ℝ) ^ 100 ≤ q.t := by exact_mod_cast q.t_ge
  have hL := half_le_log_X q
  have h : (1e32 : ℝ) ≤ √(log ((B q : ℝ) ^ 2)) := by
    rw [Real.le_sqrt' (by norm_num), log_B_sq]
    nlinarith
  rw [β]; linarith

lemma β_one : 1 ≤ β q := le_trans (by norm_num) (β_lower q)
lemma β_pos : 0 < β q := lt_of_lt_of_le zero_lt_one (β_one q)

lemma base_var : (β q)⁻¹ ^ 2 * log ((B q : ℝ)^2) = 1e-16 := by
  have hl : 0 < log ((B q : ℝ)^2) := log_B_sq_pos q
  rw [β, inv_pow, mul_pow, sq_sqrt hl.le]
  field_simp
  norm_num

lemma bin_var : (β q)⁻¹ ^ 2 * log ((H q : ℝ)^2) ≤ 1e-16 := by
  rw [← base_var q]
  have : 0 < H q := NeZero.pos _
  gcongr
  exact Nat.le_of_dvd (NeZero.pos _) (H_dvd_B q)

lemma refine_error :
    (β q)⁻¹ ^ 2 * (log ((B q : ℝ)^2) - log ((H q : ℝ)^2)) ≤ 1e-52 := by
  -- The extra digit accounts for one of the t + 1 equal shares of the base variance.
  have ht : (10 : ℝ) ^ 100 ≤ q.t := by exact_mod_cast q.t_ge
  apply le_of_mul_le_mul_right _ (show 0 < (q.t : ℝ) + 1 by positivity)
  calc
    _ = (β q)⁻¹ ^ 2 * log ((B q : ℝ) ^ 2) := by
      rw [log_B_sq, H_real, ← pow_mul, Real.log_pow]
      push_cast
      ring
    _ = 1e-16 := base_var q
    _ ≤ _ := by linarith

/-- Gaussian tail scale coefficient, before multiplying by fourth root
of torus distance (and extra factor 16 for calls at that strike). -/
def scale (q : Param) (d b : ℝ) : ℝ :=
  1000 * (log ((H q : ℝ)^2) + 1) * √√(4*H q*d*b)

/-- Chaining charge for joins. J is a literal-service constant (≥1)
dominating the diameter constant. -/
def eta (q : Param) (J d b w : ℝ) : ℝ :=
  36*d * (16 * scale q d b * √√(4*J/√w))

/-- Total slope allowance on any packet rectangle of total depth ≤a.
J dominates packet cost constant as well. -/
def loss (J d w a : ℝ) : ℝ := J * a * (1+log (2*d*w/a))

/-- Total depth on a grid. -/
def depth (d w n : ℝ) : ℝ := d * (w/n^2)

/-- Bound on d₁ difference between synthesized flag and grid direct sum. -/
def fee (q : Param) (J d b w n : ℝ) : ℝ :=
  eta q J d b w + 2 * loss J d w (depth d w n)

lemma one_le_H : (1 : ℝ) ≤ H q := by exact_mod_cast NeZero.pos (H q)

/-- `log (H ^ 2) ≥ 0` and `4 * H * d * b ≥ 1`, so `scale ≥ 1000 * 1 * 1`. -/
lemma scale_one {d b : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 1 ≤ scale q d b := by
  have hH := one_le_H q
  have hl : 0 ≤ log ((H q : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ hH)
  have h4 : 1 ≤ 4 * (H q : ℝ) * d * b :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hd) hb
  have hs : 1 ≤ √√(4 * (H q : ℝ) * d * b) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h4)
  unfold scale
  nlinarith

lemma eta_nonneg {J d b w : ℝ} (hd : 1 ≤ d) (hb : 1 ≤ b) : 0 ≤ eta q J d b w := by
  have : 0 ≤ scale q d b := zero_le_one.trans (scale_one _ hd hb)
  unfold eta; positivity

lemma log_nonneg₂ {d w a : ℝ} (hd : 1 ≤ d) (hw : 1 ≤ w) (ha : a ∈ Set.Ioc 0 1) :
    0 ≤ log (2*d*w/a) := by
  -- `a ≤ 1 ≤ d * w ≤ 2 * d * w`
  apply Real.log_nonneg
  rw [le_div_iff₀ ha.1, one_mul]
  nlinarith [one_le_mul_of_one_le_of_one_le hd hw, ha.2]

lemma loss_nonneg {J d w a : ℝ} (hJ : 0 ≤ J) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (ha : a ∈ Set.Ioc 0 1) : 0 ≤ loss J d w a := by
  have := log_nonneg₂ hd hw ha
  have := ha.1
  unfold loss; positivity

/-- The tangent bound for `x * (1 + log (C / x))` at `x = C / U`.
We can replace the intercept `C / U` by any upper bound `b`. -/
private lemma loss_tangent {x C U b : ℝ} (hx : 0 < x) (hC : 0 < C) (hU : 0 < U)
    (h : C ≤ U * b) :
    x * (1 + log (C / x)) ≤ x * log U + b := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < C / x / U by positivity)
  rw [Real.log_div (by positivity) hU.ne'] at ht
  have bound := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub x (_ / _), ← mul_div_assoc, mul_div_cancel₀ _ hx.ne'] at bound
  linear_combination bound + (div_le_iff₀' hU).mpr h

lemma sum_loss {J w a : ℝ} (hJ : 0 ≤ J) {d : ℕ} (hd : 1 ≤ (d:ℝ)) (hw : 1 ≤ w)
    (ha : a ∈ Set.Ioc 0 1) (b : Fin d → ℝ) (hb : ∀ i, 0 < b i) (hs : ∑ i, b i ≤ a) :
    ∑ i, J * b i * log (2*w/b i) ≤ loss J d w a := by
  let l := log (2*d*w/a)
  simp_rw [mul_assoc J, ← Finset.mul_sum]
  rw [loss, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hJ
  have hd' : 0 < (d:ℝ) := zero_lt_one.trans_le hd
  refine le_trans (b := ∑ i, (b i * l + a/d)) (Finset.sum_le_sum ?_) ?_
  · intro i _
    -- Give each coordinate the same intercept a/d.
    have ha' := ha.1
    have eq : 2 * w = 2 * d * w / a * (a / d) := by field_simp
    refine le_trans ?_ (loss_tangent (hb i) (by positivity) (by positivity) eq.le)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hb i).le
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    unfold l
    linarith [mul_le_mul_of_nonneg_right hs (log_nonneg₂ hd hw ha)]

/-- For all three grids, use the depth cap as the intercept.
The slope is at most `(1 + e + k) * log T`, regardless of the actual depth. -/
private lemma capped_loss {T J d w a : ℝ} {e k r : ℕ} (ht : 10 ^ 100 ≤ T)
    (hj : J ∈ Set.Icc 1 T) (hd : 0 < d) (hw : 0 < w)
    (he : d * w ≤ T ^ e) (hn : (e : ℝ) ≤ T ^ 3)
    (ha : a ∈ Set.Ioc 0 (1 / T ^ k)) (hk : k ≤ 50) (hr : k = r + 7) :
    loss J d w a ≤ 1 / T ^ r := by
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  obtain ⟨ap, ak⟩ := ha
  have size : 2 * d * w ≤ T ^ (1 + e + k) * (1 / T ^ k) := by
    rw [pow_add, mul_assoc (T ^ (1 + e)), mul_one_div, div_self (by positivity), mul_one,
      pow_add, pow_one, mul_assoc 2]
    exact mul_le_mul (by linarith) he (by positivity) tp.le
  have slope : log (T ^ (1 + e + k)) ≤ T ^ 5 := by
    have h : ((1 + e + k : ℕ) : ℝ) ≤ T ^ 4 := by
      have := mul_le_mul_of_nonneg_right ht (pow_nonneg tp.le 3)
      have : (k : ℝ) ≤ 50 := by exact_mod_cast hk
      push_cast
      linarith [one_le_pow₀ t (n := 3)]
    rw [Real.log_pow, pow_succ T 4]
    exact mul_le_mul h (Real.log_le_self tp.le) (Real.log_nonneg t) (by positivity)
  have few : a * (1 + log (2 * d * w / a)) ≤ 1 / T ^ k * T ^ 6 := by
    refine (loss_tangent ap (by positivity) (by positivity) size).trans ?_
    have linear := mul_le_mul ak slope (Real.log_nonneg (one_le_pow₀ t)) (by positivity)
    refine (add_le_add linear le_rfl).trans ?_
    rw [← mul_add_one]
    gcongr
    nlinarith [one_le_pow₀ t (n := 5), mul_le_mul_of_nonneg_right ht (pow_nonneg tp.le 5)]
  rw [loss, mul_assoc]
  refine (mul_le_mul_of_nonneg_left few (zero_le_one.trans hj.1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hj.2 (by positivity)).trans_eq (by rw [hr]; field_simp; ring)

/-- Uniform estimate for propagation, detector and high strike. The factor
`H²` in the width pays for the fourth root of `H`, leaving only a logarithm. -/
private lemma fee_bound {T J d b w R n : ℝ} {e : ℕ} (ht : 10 ^ 100 ≤ T)
    (hj : J ∈ Set.Icc 1 T) (hd : 1 ≤ d) (hb : 0 < b) (hdR : d ≤ R)
    (hbR : b ≤ R) (hR : T ^ 200 ≤ R) (hw : (H q : ℝ) ^ 2 * R ^ 14 ≤ w)
    (he : d * w ≤ T ^ e) (hn : (e : ℝ) ≤ T ^ 3)
    (dep : depth d w n ∈ Set.Ioc 0 (1 / T ^ 50)) :
    1 ≤ w ∧ depth d w n ∈ Set.Ioc 0 0.1 ∧ fee q J d b w n ≤ 3 / T ^ 40 := by
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  have hp := zero_lt_one.trans_le (one_le_H q)
  have dp := zero_lt_one.trans_le hd
  have jp := zero_lt_one.trans_le hj.1
  have rp := hb.trans_le hbR
  have hwH := (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (hd.trans hdR))).trans hw
  have hw1 := (one_le_pow₀ (one_le_H q)).trans hwH
  have wp := zero_lt_one.trans_le hw1
  have hl : log ((H q : ℝ) ^ 2) ≤ T ^ 4 := by
    refine (Real.log_le_log (by positivity)
      (hwH.trans ((le_mul_of_one_le_left wp.le hd).trans he))).trans ?_
    rw [Real.log_pow, show T ^ 4 = T ^ 3 * T by ring]
    exact mul_le_mul hn (Real.log_le_self tp.le) (Real.log_nonneg t) (by positivity)
  have hs : (H q : ℝ) * R ^ 7 ≤ √w :=
    Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul]; exact hw)
  -- After dividing by √w, the product under the fourth root is at most 1/(R*T^46)^4.
  have hroot : √√(4 * H q * d * b) * √√(4 * J / √w) ≤ 1 / (R * T ^ 46) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
    apply sqrt_sqrt_le (by positivity)
    rw [← mul_div_assoc, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 4 * (H q : ℝ) * d * b * (4 * J) * (R * T ^ 46) ^ 4
        = 16 * H q * d * b * J * (R * T ^ 46) ^ 4 := by ring
      _ ≤ T * H q * R * R * T * (R * T ^ 46) ^ 4 := by gcongr; linarith; exact hj.2
      _ = H q * R ^ 6 * T ^ 186 := by ring
      _ ≤ H q * R ^ 6 * R := by gcongr; exact (pow_le_pow_right₀ t (by decide)).trans hR
      _ ≤ √w := by rw [mul_assoc, ← pow_succ]; exact hs
  have eta' : eta q J d b w ≤ 1 / T ^ 40 := by
    have hl' : log ((H q : ℝ) ^ 2) + 1 ≤ T ^ 5 := by
      nlinarith [one_le_pow₀ t (n := 4), mul_le_mul_of_nonneg_right ht (pow_nonneg tp.le 4)]
    have := Real.log_nonneg (one_le_pow₀ (one_le_H q) (n := 2))
    calc eta q J d b w = 576000 * (log ((H q : ℝ) ^ 2) + 1) * d *
        (√√(4 * H q * d * b) * √√(4 * J / √w)) := by unfold eta scale; ring
      _ ≤ T * T ^ 5 * R * (1 / (R * T ^ 46)) := by gcongr; linarith
      _ = 1 / T ^ 40 := by field_simp
  have lg := capped_loss ht hj dp wp he hn dep (by decide) (r := 43) rfl
  refine ⟨hw1, ⟨dep.1, dep.2.trans ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ t (n := 50) (by decide)]
  · unfold fee
    rw [show (3 : ℝ) / T ^ 40 = 1 / T ^ 40 + 2 * (1 / T ^ 40) by ring]
    linarith [lg.trans (show 1 / T ^ 43 ≤ 1 / T ^ 40 by gcongr; norm_num)]

/-- For propagation from N to 2N one may set `w = H² 2^m` with `m = t+j`.
Both the depth and the fee then decay faster than required for summability. -/
lemma fee_step (j : ℕ) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    ∃ w, 1 ≤ w ∧ depth 4 w (N q j) ∈ Set.Ioc 0 0.1 ∧
      4 * fee q J 4 1 w (N q j) ≤ 1e-23 / ((j + 1) * (j + 2)) := by
  let m := q.t + j
  have ht := q.t_ge
  have hm : 10 ^ 100 ≤ m := by omega
  have h : (10 : ℝ) ^ 100 ≤ m := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ m := by linarith
  have h2 : (2 : ℝ) ≤ m := by linarith
  have tm : (q.t : ℝ) ≤ m := by exact_mod_cast Nat.le_add_right q.t j
  -- The dyadic factor absorbs the full reserve R^14 with R = m^200.
  have poly : (m : ℝ) ^ 2800 ≤ 2 ^ m := by
    have le : m ≤ 2 ^ (m / 4096 + 12) := by
      have := Nat.lt_two_pow_self (n := m / 4096)
      rw [pow_add]; omega
    refine (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast le : (m : ℝ) ≤ 2 ^ (m / 4096 + 12)) 2800).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have wp := le_self_pow₀ h1 (n := 200) (by decide)
  have hp := zero_lt_one.trans_le (one_le_H q)
  let w := (H q : ℝ) ^ 2 * 2 ^ m
  suffices 1 ≤ w ∧ depth 4 w (N q j) ∈ Set.Ioc 0 0.1 ∧
      fee q J 4 1 w (N q j) ≤ 3 / (m : ℝ) ^ 40 by
    obtain ⟨hw, hd, hf⟩ := this
    refine ⟨w, hw, hd, (mul_le_mul_of_nonneg_left hf (by norm_num)).trans ?_⟩
    have hj : (j : ℝ) + 2 ≤ m := by exact_mod_cast (show j + 2 ≤ m by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (m : ℝ)),
      pow_le_pow_right₀ h1 (show 3 ≤ 40 by decide)]
  unfold w
  refine fee_bound q (n := N q j) (e := 2 + q.t * (q.t * 2) + m)
    h ⟨hJ.1, hJ.2.trans tm⟩ (by norm_num : (1 : ℝ) ≤ 4) zero_lt_one
    (by linarith : 4 ≤ (m : ℝ) ^ 200) (h1.trans wp) le_rfl
    (mul_le_mul_of_nonneg_left (by rw [← pow_mul]; exact poly) (sq_nonneg _)) ?_ ?_ ?_
  · rw [H_real, Param.X_eq, ← pow_mul, ← pow_mul, ← pow_add,
      show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, ← add_assoc]
    exact pow_le_pow_left₀ (by norm_num) h2 _
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (m : ℝ))]
  · have hn : (N q j : ℝ) = H q * 2 ^ m := by unfold N B m; rw [q.r_eq, pow_add]; push_cast; ring
    rw [hn, depth]
    refine ⟨by positivity, ?_⟩
    field_simp
    nlinarith [pow_le_pow_right₀ h1 (show 51 ≤ 2800 by decide),
      mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 50)]

/-- Numerical conditions for final uses of synthesis. -/
structure Fits (q : Param) (J d b w n a err : ℝ) : Prop where
  width : 1 ≤ w
  grid : depth d w n ∈ Set.Ioc 0 0.1
  deep : a ∈ Set.Ioc 0 0.1
  low : loss J d w a ≤ 1
  small : ∃ r : ℝ, 0 < r ∧
    (1e-21:ℝ)⁻¹ * (loss J d w a + r) + fee q J d b w n / r ≤ err

/-- The same argument handles the fixed detector and the high strike.
Use the slack 1/T^20 and bound each loss at a cap, even when the much
finer grid belongs to a different scale. -/
private lemma fits_scale (p : Param) {T J d b w R a err : ℝ} {e : ℕ}
    (ht : 10 ^ 100 ≤ T) (htp : T ≤ p.X) (hj : J ∈ Set.Icc 1 T)
    (hd : 1 ≤ d) (hb : 0 < b) (hH : (H q : ℝ) ≤ R) (hdR : d ≤ R) (hbR : b ≤ R)
    (hR : T ^ 200 ≤ R) (hw : R ^ 16 ≤ w)
    (he : d * w ≤ T ^ e) (hn : (e : ℝ) ≤ T ^ 3) (hp : d * w ≤ p.X ^ 3000000000)
    (ha : a ∈ Set.Ioc 0 (1 / T ^ 20)) (herr : 1 / T ^ 10 ≤ err) :
    Fits q J d b w p.D a err := by
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  have hw1 := (one_le_pow₀ ((one_le_pow₀ t).trans hR) (n := 16)).trans hw
  have wp := zero_lt_one.trans_le hw1
  have dep : depth d w p.D ∈ Set.Ioc 0 (1 / T ^ 50) := by
    have := p.D_pos
    refine ⟨by unfold depth; positivity, ?_⟩
    rw [depth, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      p.D_real, ← pow_mul]
    refine (mul_le_mul hp (pow_le_pow_left₀ tp.le htp 50) (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ p.one_lt_X.le (by norm_num [Param.B])
  obtain ⟨_, grid, fee'⟩ := fee_bound q ht hj hd hb hdR hbR hR
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH 2) (by positivity)).trans
      (by rw [← pow_add]; exact hw)) he hn dep
  have low := capped_loss ht hj (zero_lt_one.trans_le hd) wp he hn ha (by decide) (r := 13) rfl
  have sm {k : ℕ} (hk : k ≠ 0) : 1 / T ^ k ≤ 0.1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ t hk]
  refine ⟨hw1, grid, ⟨ha.1, ha.2.trans (sm (by decide))⟩,
    low.trans ((sm (by decide)).trans (by norm_num)), 1 / T ^ 20, by positivity, ?_⟩
  apply le_trans _ herr
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add low le_rfl) (by positivity))
    (div_le_div_of_nonneg_right fee' (by positivity))).trans ?_
  field_simp
  have h : 1e22 ≤ T ^ 3 := by linarith [le_self_pow₀ t (n := 3) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg tp.le 10),
    pow_le_pow_right₀ t (by norm_num : 3 ≤ 10), one_le_pow₀ t (n := 10)]

lemma detect (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ))
    (hf : (f q : ℝ) ≤ p.t) (hp : q.X ≤ p.X) :
    Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) := by
  have t := X_ge q
  have x := q.one_lt_X.le
  have hB : q.X ^ 200 ≤ B q := by
    rw [B_real]
    exact pow_le_pow_right₀ x (by have := q.t_ge; omega)
  have fB : (f q : ℝ) = q.X ^ ((q.t + 1) * 16) := by rw [f_real, B_real, pow_mul]
  have tf := t_lt_X q
  refine fits_scale q p t hp ⟨hJ.1, hJ.2.trans tf.le⟩ le_rfl
    (by exact_mod_cast NeZero.pos _) ?_ ?_ le_rfl hB (f_real q).ge
    (by rw [one_mul]; exact fB.le) ?_ ?_ ?_ ?_
  · exact_mod_cast Nat.le_of_dvd (NeZero.pos _) (H_dvd_B q)
  · exact (one_le_pow₀ x).trans hB
  · push_cast
    nlinarith [pow_le_pow_right₀ x (show 2 ≤ 3 by decide)]
  · rw [one_mul]
    exact hf.trans ((t_lt_X p).le.trans (le_self_pow₀ p.one_lt_X.le (by norm_num)))
  · rw [h₀_real, fB]
    have := q.X_pos
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ q.X) (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ x (by have := q.t_ge; omega)
  · rw [div_le_div_iff₀ (pow_pos q.X_pos _) (by norm_num)]
    linarith [le_self_pow₀ x (n := 10) (by norm_num)]

lemma high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hp : (H q : ℝ) ≤ p.t) {w : ℝ} (hw : w ∈ Set.Icc (p.A0 / 2 : ℝ) (2 * (p.A0 : ℝ))) :
    Fits q J p.d p.W w p.D (p.P ^ (-0.2 : ℝ)) (p.P ^ (-0.1 : ℝ)) := by
  have tx := X_ge p
  have x := p.one_lt_X.le
  have h₂ : 2 ≤ p.X := by linarith
  have dim : (p.d : ℝ) * w ≤ p.X ^ 3000000000 := by
    refine (mul_le_mul_of_nonneg_left hw.2 (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
      (by positivity)) (by positivity)).trans ?_
    rw [p.d_real, p.A0_real, Param.P, ← pow_mul, ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ x (by norm_num [Param.C])
  rw [p.inv_power 20 (by norm_num), p.inv_power 10 (by norm_num)]
  refine fits_scale q p tx le_rfl ⟨hJ.1, hJ.2.trans (t_lt_X p).le⟩
    (by exact_mod_cast p.d_pos) (Nat.cast_pos.mpr p.W_pos) ?_ ?_ le_rfl ?_ ?_
    dim ?_ dim ⟨by have := p.X_pos; positivity, le_rfl⟩ le_rfl
  · rw [p.W_real]
    exact (hp.trans (t_lt_X p).le).trans (le_self_pow₀ x (by decide))
  · rw [p.d_real, p.W_real]
    exact pow_le_pow_right₀ x (by norm_num)
  · rw [p.W_real]
    exact pow_le_pow_right₀ x (by norm_num)
  · apply le_trans _ hw.1
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    rw [p.W_real, p.A0_real, Param.P, ← pow_mul, ← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ x (by norm_num [Param.C])
  · norm_num
    linarith [le_self_pow₀ x (n := 3) (by decide)]

lemma outer (J : ℝ) (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    ∀ᶠ p : Param in large,
      (∃ j, N q j = p.D) ∧
      Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) ∧
      ∀ w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ)),
        Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  have et (a : ℝ) : ∀ᶠ p : Param in large, a ≤ p.t :=
    (tendsto_natCast_atTop_atTop.comp Param.tendsto_t).eventually (eventually_ge_atTop a)
  filter_upwards [Param.tendsto_t.eventually (eventually_ge_atTop (initialExp q)),
    et (f q), et J, et (H q), et q.X] with p h₁ h₂ h₃ h₄ h₅
  refine ⟨?_, detect q p hJ h₂ (h₅.trans (t_lt_X p).le), fun _ => high q p ⟨hJ.1,h₃⟩ h₄⟩
  have h : initialExp q ≤ 100*Param.B*p.t :=
    h₁.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨_, by rw [N_dyadic, p.D_dyadic, Nat.add_sub_of_le h]⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
