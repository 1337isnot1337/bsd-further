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

Since `q.t ≥ 10 ^ 100`, `X = 2 ^ t` exceeds both `t` and `10 ^ 120`.
Then `H = X ^ t`, `B = X ^ (t + 1)` and `f = B ^ 16`. -/

lemma H_real : (H q : ℝ) = q.X ^ q.t := by simp [H, Param.X]

lemma B_real : (B q : ℝ) = q.X ^ (q.t + 1) := by simp [B, H, Param.X, pow_succ]

lemma f_real : (f q : ℝ) = (B q : ℝ) ^ 16 := by simp [f]

/-- `t < 2 ^ t = X`. -/
lemma t_lt_X : (q.t : ℝ) < q.X := by
  rw [Param.X_eq]; exact_mod_cast Nat.lt_two_pow_self

lemma X_ge : (10 : ℝ) ^ 120 ≤ q.X := by
  simpa using q.absorb (a := 10 ^ 120) (k := 0) (n := 1) (by norm_num) (by decide) (by decide)

/-- `B = X ^ (t + 1) ≥ X ^ 20` because `t ≥ 19`. -/
lemma X_pow_le_B : q.X ^ 20 ≤ B q := by
  have ht : 19 ≤ q.t := (by norm_num : 19 ≤ 10 ^ 100).trans q.t_ge
  rw [B_real]; exact pow_le_pow_right₀ q.one_lt_X.le (by omega)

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

/-- `f = B ^ 16 ≥ B ≥ X ≥ 10 ^ 120`, so `h₀ = 1 / f ≤ 10 ^ -120`. -/
lemma h₀_bounds : 0 < (h₀ q : ℝ) ∧ (h₀ q : ℝ) < 0.01 := by
  have hB : q.X ≤ B q :=
    (le_self_pow₀ q.one_lt_X.le (by norm_num)).trans (X_pow_le_B q)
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
  have : log ((B q : ℝ)^2) - log ((H q : ℝ)^2) = log ((q.r : ℝ)^2) := by
    have h₁ : 0 < H q := NeZero.pos _
    have h₂ := q.r_pos
    rw [B, Nat.cast_mul, mul_pow, log_mul (by positivity) (by positivity)]
    ring
  -- `log (r ^ 2) / (10 ^ 16 * log (B ^ 2)) = 1 / (10 ^ 16 * (t + 1))` and `t ≥ 10 ^ 100`.
  have ht : (10 : ℝ) ^ 100 ≤ q.t := by exact_mod_cast q.t_ge
  have hL := half_le_log_X q
  rw [this, β, inv_pow, mul_pow, sq_sqrt (log_B_sq_pos q).le, log_B_sq,
    show log ((q.r : ℝ) ^ 2) = 2 * log q.X by rw [Real.log_pow]; rfl,
    inv_mul_le_iff₀ (mul_pos (by norm_num) (mul_pos (by positivity) (by linarith)))]
  nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ log q.X)]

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

/-- `H = X ^ t ≥ X ≥ 2`. -/
lemma two_le_H : (2 : ℝ) ≤ H q := by
  have ht : 1 ≤ q.t := (by norm_num : 1 ≤ 10 ^ 100).trans q.t_ge
  rw [H_real]
  exact le_trans (by linarith [X_ge q]) (le_self_pow₀ q.one_lt_X.le (by omega))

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
    have ha' := ha.1
    have hi := hb i
    rw [show 2*w/b i = 2*d*w/a * (a/d/b i) by field_simp,
      log_mul (by positivity) (by positivity), mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_comm, ← le_div_iff₀ hi]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hd'.ne']
    unfold l
    linarith [mul_le_mul_of_nonneg_right hs (log_nonneg₂ hd hw ha)]

/-- Width used in passing from N to 2N. -/
def width (q : Param) (j : ℕ) : ℝ := (N q j : ℝ)^2 / (q.X * 2^j)

lemma N_real (j : ℕ) : (N q j : ℝ) = H q * (q.X * 2 ^ j) := by
  unfold N B Param.X; push_cast; ring

lemma one_le_X_mul (j : ℕ) : 1 ≤ q.X * 2 ^ j :=
  one_le_mul_of_one_le_of_one_le q.one_lt_X.le (one_le_pow₀ (by norm_num))

/-- `width = H ^ 2 * (X * 2 ^ j) ≥ X * 2 ^ j ≥ 1`. -/
lemma width_one (j : ℕ) : 1 ≤ width q j := by
  have hs := one_le_X_mul q j
  have hH := one_le_H q
  have hHs : q.X * 2 ^ j ≤ H q * (q.X * 2 ^ j) := le_mul_of_one_le_left (by linarith) hH
  rw [width, N_real, one_le_div (by linarith)]
  exact hHs.trans (le_self_pow₀ (hs.trans hHs) two_ne_zero)

/-- `depth 4 (width q j) (N q j) = 4 / (X * 2 ^ j)` and `X * 2 ^ j ≥ X ≥ 10 ^ 120`. -/
lemma depth_step (j : ℕ) : depth 4 (width q j) (N q j) ∈ Set.Ioc 0 0.1 := by
  have hs : (10 : ℝ) ^ 120 ≤ q.X * 2 ^ j :=
    (X_ge q).trans (le_mul_of_one_le_right q.X_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hH : (0 : ℝ) < H q := by linarith [one_le_H q]
  have : depth 4 (width q j) (N q j) = 4 / (q.X * 2 ^ j) := by
    rw [depth, width, N_real]; field_simp
  rw [this]
  exact ⟨div_pos (by norm_num) (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith⟩

/-- Combine the two fourth roots in `eta`. Once the coefficient is at most `C`,
the target `1 / T` only requires a polynomial lower bound on the width. -/
private lemma eta_le_of_square {J d b w C T : ℝ} (hd : 0 < d) (hb : 0 < b) (hw : 0 < w)
    (hC : 0 < C) (hT : 0 < T) (hc : 576000 * (log ((H q : ℝ) ^ 2) + 1) * d ≤ C)
    (h : (16 * (H q * d) * b * J * (C * T) ^ 4) ^ 2 ≤ w) :
    eta q J d b w ≤ 1 / T := by
  calc
    eta q J d b w = 576000 * (log ((H q : ℝ) ^ 2) + 1) * d *
        (√√(4 * (H q : ℝ) * d * b) * √√(4 * J / √w)) := by
          unfold eta scale
          ring
    _ ≤ C * (1 / (C * T)) := by
      refine mul_le_mul hc ?_ (by positivity) hC.le
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
      apply sqrt_sqrt_le (by positivity)
      rw [← mul_div_assoc, div_pow, one_pow,
        div_le_div_iff₀ (Real.sqrt_pos.mpr hw) (by positivity), one_mul]
      rw [show 4 * (H q : ℝ) * d * b * (4 * J) = 16 * (H q * d) * b * J by ring]
      exact Real.le_sqrt_of_sq_le h
    _ = 1 / T := by field_simp

/-- With `m = t + j`, the strike `X * 2 ^ j` is `2 ^ m`. Both logarithms are
bounded by the grid logarithm, and the same dyadic bound gives `1 / m ^ 4`
for each of the two terms in the fee. -/
lemma fee_step (j : ℕ) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    4 * fee q J 4 1 (width q j) (N q j) ≤ 1e-23 / ((j+1)*(j+2)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = q.t + j := ⟨_, rfl⟩
  have hS : q.X * 2 ^ j = 2 ^ m := by rw [Param.X_eq, hm, pow_add]
  have hmN : 10 ^ 100 ≤ m := by have := q.t_ge; omega
  have hm100 : (10 : ℝ) ^ 100 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm100
  have hm0 : (0 : ℝ) < m := by linarith
  have htm : (q.t : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hjm : (j : ℝ) + 2 ≤ m := by
    have : j + 2 ≤ m := by have := (by norm_num : 2 ≤ 10 ^ 100).trans q.t_ge; omega
    exact_mod_cast this
  have hJ0 : 0 ≤ J := by linarith [hJ.1]
  have hJm : J ≤ m := hJ.2.trans htm
  have hpoly {a : ℝ} {k : ℕ} (ha : a ≤ 1e120) (hk : k ≤ 50) : a * (m : ℝ) ^ k ≤ 2 ^ m := by
    refine le_trans ?_ (Param.dyadic_envelope hmN)
    refine mul_le_mul ha ?_ (by positivity) (by norm_num)
    exact (pow_le_pow_right₀ hm1 hk).trans (pow_le_pow_left₀ hm0.le (by linarith) _)
  have hy : 0 < (H q : ℝ) := by linarith [one_le_H q]
  have hN : (N q j : ℝ) = H q * 2 ^ m := by rw [N_real, hS]
  have hW : width q j = (H q : ℝ) ^ 2 * 2 ^ m := by
    rw [width, hN, hS]; field_simp
  have hlog : 1 + log (2 * (N q j : ℝ) ^ 2) ≤ 6 * (m : ℝ) ^ 2 := by
    rw [N_dyadic, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_succ', Real.log_pow,
      initialExp, add_assoc (q.t * q.t), ← hm]
    push_cast
    have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h20 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    calc _ ≤ 1 + (((m : ℝ) * m + m) * 2 + 1) * 1 := by gcongr
      _ ≤ _ := by nlinarith
  have heta : eta q J 4 1 (width q j) ≤ 1 / (m : ℝ) ^ 4 := by
    rw [hW]
    refine eta_le_of_square q (C := 1e8 * (m : ℝ) ^ 2) (by norm_num) zero_lt_one
      (by positivity) (by positivity) (by positivity) ?_ ?_
    · have hHN : (H q : ℝ) ≤ N q j := by
        exact_mod_cast Nat.le_of_dvd (NeZero.pos _) ((H_dvd_B q).trans (B_dvd_N q j))
      have hs : (H q : ℝ) ^ 2 ≤ 2 * (N q j : ℝ) ^ 2 :=
        (pow_le_pow_left₀ hy.le hHN 2).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
      linarith only [hlog, Real.log_le_log (pow_pos hy 2) hs, sq_nonneg (m : ℝ)]
    · -- The factor H² cancels, leaving exactly the fiftieth power in the dyadic bound.
      calc _ ≤ (16 * ((H q : ℝ) * 4) * 1 * m * (1e8 * (m : ℝ) ^ 2 * m ^ 4) ^ 4) ^ 2 := by
              gcongr
        _ = (H q : ℝ) ^ 2 * ((64 * (1e8 : ℝ) ^ 4) ^ 2 * (m : ℝ) ^ 50) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpoly (by norm_num) (by norm_num)) (sq_nonneg _)
  have hloss : loss J 4 (width q j) (depth 4 (width q j) (N q j)) ≤ 1 / (m : ℝ) ^ 4 := by
    have hdepth : depth 4 (width q j) (N q j) = 4 / 2 ^ m := by
      rw [depth, hW, hN]; field_simp
    rw [loss, hdepth, show 2 * 4 * width q j / (4 / 2 ^ m) = 2 * (N q j : ℝ) ^ 2 by
      rw [width, hS]; field_simp]
    calc _ ≤ J * (4 / 2 ^ m) * (6 * m ^ 2) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ m * (4 / 2 ^ m) * (6 * m ^ 2) := by gcongr
      _ = 24 * (m : ℝ) ^ 3 / 2 ^ m := by ring
      _ ≤ 1 / (m : ℝ) ^ 4 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc, ← pow_add]
          exact hpoly (by norm_num) (by norm_num)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc 4 * fee q J 4 1 (width q j) (N q j)
      ≤ 4 * (1 / (m : ℝ) ^ 4 + 2 * (1 / (m : ℝ) ^ 4)) := by unfold fee; gcongr
    _ = 12 / (m : ℝ) ^ 4 := by ring
    _ ≤ 1e-23 / ((j + 1) * (j + 2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ ≤ (1e-23 * (m : ℝ) ^ 2) * ((m : ℝ) * m) := by gcongr <;> nlinarith
          _ = _ := by ring

/-- Numerical conditions for final uses of synthesis. -/
structure Fits (q : Param) (J d b w n a err : ℝ) : Prop where
  width : 1 ≤ w
  grid : depth d w n ∈ Set.Ioc 0 0.1
  deep : a ∈ Set.Ioc 0 0.1
  low : loss J d w a ≤ 1
  small : ∃ r : ℝ, 0 < r ∧
    (1e-21:ℝ)⁻¹ * (loss J d w a + r) + fee q J d b w n / r ≤ err

/-- Suppose `d, b > 0`, `1 ≤ J ≤ T` and `1728000 ≤ T`. If `R` bounds `H * d`, `b` and
`T ^ 5`, then at width `w ≥ R ^ 16` the two fourth roots together contribute at most
`1 / (R * T ^ 2)`. The remaining factor is at most `1728000 * R`. -/
private lemma eta_le_of_width {J d b w R T : ℝ} (hJ : J ∈ Set.Icc 1 T)
    (hd : 0 < d) (hb : 0 < b) (hHd : H q * d ≤ R) (hbR : b ≤ R)
    (hw : R ^ 16 ≤ w) (hT : 1728000 ≤ T) (hR : T ^ 5 ≤ R) :
    eta q J d b w ≤ 1 / T := by
  have hT0 : 0 < T := by linarith
  have h16 : 16 ≤ T := by linarith
  have hJT := hJ.2
  have hR0 := hb.trans_le hbR
  have hJ0 := zero_lt_one.trans_le hJ.1
  have hH := one_le_H q
  have hlog : log ((H q : ℝ) ^ 2) + 1 ≤ 3 * H q := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (H q) : (0 : ℝ) ≤ H q)]
  refine eta_le_of_square q hd hb ((pow_pos hR0 16).trans_le hw) (mul_pos hT0 hR0) hT0 ?_ ?_
  · calc _ ≤ 576000 * (3 * H q) * d := by gcongr
      _ = 1728000 * (H q * d) := by ring
      _ ≤ T * R := by gcongr
  · calc _ ≤ (T * R * R * T * (T * R * T) ^ 4) ^ 2 := by gcongr
      _ = ((T ^ 5) ^ 2 * R ^ 6) ^ 2 := by ring
      _ ≤ (R ^ 2 * R ^ 6) ^ 2 := by gcongr
      _ = R ^ 16 := by ring
      _ ≤ w := hw

/-- For either grid, only a one-sided depth bound is needed. Majorize
the logarithm at the cap plus a linear error in cap/depth. -/
private lemma capped_loss {T J d w a : ℝ} {e k r : ℕ} (ht : 10^120 ≤ T)
    (hj : J ∈ Set.Icc 1 T) (hd : 0 < d) (hw : 0 < w)
    (he : d*w ≤ T^e) (hn : (e:ℝ) ≤ T^2)
    (ha : a ∈ Set.Ioc 0 (1/T^k)) (hk : k ≤ 50) (hr : k = r+6) :
    loss J d w a ≤ 1/T^r := by
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  obtain ⟨ap,ak⟩ := ha
  have logb : log (2*d*w/a) ≤ T^4 + (1/T^k/a - 1) := by
    have le : 2*d*w/a ≤ T^(1+e+k) * (1/T^k/a) := by
      rw [← mul_div_assoc, pow_add, mul_assoc (T^(1+e)), mul_one_div, div_self (by positivity),
        mul_one, pow_add, pow_one, mul_assoc 2]
      gcongr; linarith
    apply (Real.log_le_log (by positivity) le).trans
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    refine add_le_add ?_ (Real.log_le_sub_one_of_pos (by positivity))
    have h : ((1+e+k : ℕ):ℝ) ≤ T^3 := by
      have := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
      have : (k : ℝ) ≤ 50 := by exact_mod_cast hk
      push_cast
      nlinarith
    rw [show T^4 = T^3 * T by ring]
    exact mul_le_mul h (Real.log_le_self tp.le) (Real.log_nonneg t) (by positivity)
  have few : a * (1 + log (2*d*w/a)) ≤ 1/T^k * T^5 := by
    have h := mul_le_mul_of_nonneg_left logb ap.le
    rw [mul_add a, mul_sub a (_/_), mul_div_cancel₀ _ ap.ne'] at h
    have t5 : T^4 + 1 ≤ T^5 := by
      nlinarith [one_le_pow₀ t (n := 4),mul_le_mul_of_nonneg_right ht (pow_nonneg tp.le 4)]
    linear_combination h + T^4*ak + 1/T^k*t5
  rw [loss, mul_assoc]
  refine (mul_le_mul_of_nonneg_left few (zero_le_one.trans hj.1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hj.2 (by positivity)).trans_eq (by rw [hr]; field_simp; ring)

/-- The same argument handles the fixed detector and the high strike.
Use the slack 1/T^20 and bound each loss at a cap, even when the much
finer grid belongs to a different scale. -/
private lemma fits_scale (p : Param) {T J d b w R a err : ℝ} {e : ℕ}
    (ht : 10^120 ≤ T) (htp : T ≤ p.X) (hj : J ∈ Set.Icc 1 T)
    (hd : 0 < d) (hb : 0 < b) (hH : H q*d ≤ R) (hbR : b ≤ R)
    (hR : T^200 ≤ R) (hw : R^16 ≤ w)
    (he : d*w ≤ T^e) (hn : (e:ℝ) ≤ T^2) (hp : d*w ≤ p.X^3000000000)
    (ha : a ∈ Set.Ioc 0 (1/T^20)) (herr : 1/T^10 ≤ err) :
    Fits q J d b w p.D a err := by
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  have t40 : T ≤ T^40 := le_self_pow₀ t (by norm_num)
  have hw1 := (one_le_pow₀ ((one_le_pow₀ t).trans hR) (n := 16)).trans hw
  have wp := zero_lt_one.trans_le hw1
  have dep : depth d w p.D ∈ Set.Ioc 0 (1/T^50) := by
    have := p.D_pos
    refine ⟨by unfold depth; positivity, ?_⟩
    rw [depth, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      p.D_real, ← pow_mul]
    refine (mul_le_mul hp (pow_le_pow_left₀ tp.le htp 50) (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ p.one_lt_X.le (by norm_num [Param.B])
  have low := capped_loss ht hj hd wp he hn ha (by decide) (r := 14) rfl
  have lg := capped_loss ht hj hd wp he hn dep (by decide) (r := 44) rfl
  have eta' := eta_le_of_width q ⟨hj.1,hj.2.trans t40⟩ hd hb hH hbR hw
    (by linarith) (by rw [← pow_mul]; exact hR)
  have sm {k : ℕ} (hk : k ≠ 0) : 1/T^k ≤ 0.1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ t hk]
  refine ⟨hw1, ⟨dep.1,dep.2.trans (sm (by decide))⟩, ⟨ha.1,ha.2.trans (sm (by decide))⟩,
    low.trans ((sm (by decide)).trans (by norm_num)), 1/T^20, by positivity, ?_⟩
  apply le_trans _ herr
  rw [fee]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add low le_rfl) (by positivity))
    (div_le_div_of_nonneg_right (add_le_add eta'
      (mul_le_mul_of_nonneg_left lg (by norm_num))) (by positivity))).trans ?_
  field_simp
  have h : 1e22 ≤ T^4 := by linarith [le_self_pow₀ t (n := 4) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right h (pow_nonneg tp.le 10),
    pow_le_pow_right₀ t (by norm_num : 4 ≤ 10), one_le_pow₀ t (n := 10)]

lemma detect (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ))
    (hf : (f q : ℝ) ≤ p.t) (hp : q.X ≤ p.X) :
    Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) := by
  have t := X_ge q
  have x := q.one_lt_X.le
  have hB : q.X^200 ≤ B q := by
    rw [B_real]
    exact pow_le_pow_right₀ x (by have := q.t_ge; omega)
  have fB : (f q : ℝ) = q.X ^ ((q.t+1)*16) := by rw [f_real, B_real, pow_mul]
  have tf := t_lt_X q
  refine fits_scale q p t hp ⟨hJ.1,hJ.2.trans tf.le⟩ zero_lt_one
    (by exact_mod_cast NeZero.pos _) ?_ le_rfl hB (f_real q).ge
    (by rw [one_mul]; exact fB.le) ?_ ?_ ?_ ?_
  · rw [mul_one]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos _) (H_dvd_B q)
  · push_cast
    nlinarith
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
    (hp : (H q : ℝ) ≤ p.t) {w : ℝ} (hw : w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ))) :
    Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  have tx := X_ge p
  have x := p.one_lt_X.le
  have h₂ : 2 ≤ p.X := by linarith
  have dim : (p.d:ℝ)*w ≤ p.X^3000000000 := by
    refine (mul_le_mul_of_nonneg_left hw.2 (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
      (by positivity)) (by positivity)).trans ?_
    rw [p.d_real, p.A0_real, Param.P, ← pow_mul, ← pow_succ', ← pow_add]
    exact pow_le_pow_right₀ x (by norm_num [Param.C])
  rw [p.inv_power 20 (by norm_num), p.inv_power 10 (by norm_num)]
  refine fits_scale q p tx le_rfl ⟨hJ.1,hJ.2.trans (t_lt_X p).le⟩
    (Nat.cast_pos.mpr p.d_pos) (Nat.cast_pos.mpr p.W_pos) ?_ le_rfl ?_ ?_
    dim ?_ dim ⟨by have := p.X_pos; positivity,le_rfl⟩ le_rfl
  · refine (mul_le_mul_of_nonneg_right (hp.trans (t_lt_X p).le) (by positivity)).trans ?_
    rw [p.d_real, p.W_real, ← pow_succ']
    exact pow_le_pow_right₀ x (by norm_num)
  · rw [p.W_real]
    exact pow_le_pow_right₀ x (by norm_num)
  · apply le_trans _ hw.1
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    rw [p.W_real, p.A0_real, Param.P, ← pow_mul, ← pow_mul, ← pow_succ]
    exact pow_le_pow_right₀ x (by norm_num [Param.C])
  · norm_num
    nlinarith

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
