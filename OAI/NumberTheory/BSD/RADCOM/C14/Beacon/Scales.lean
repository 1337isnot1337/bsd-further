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

/-- `X = 2 ^ t ≥ 2 ^ 400 ≥ 10 ^ 120`. -/
lemma X_ge : (10 : ℝ) ^ 120 ≤ q.X := by
  rw [Param.X_eq]
  calc (10 : ℝ) ^ 120 = ((10 : ℝ) ^ 60) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ 200) ^ 2 := by
      gcongr; exact_mod_cast (by norm_num : (10 : ℕ) ^ 60 ≤ 2 ^ 200)
    _ = 2 ^ (200 * 2) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ q.t := pow_le_pow_right₀ (by norm_num) ((by norm_num : 200 * 2 ≤ 10 ^ 100).trans q.t_ge)

/-- `B = X ^ (t + 1) ≥ X ^ 20` because `t ≥ 19`. -/
lemma X_pow_le_B : q.X ^ 20 ≤ B q := by
  have ht : 19 ≤ q.t := (by norm_num : 19 ≤ 10 ^ 100).trans q.t_ge
  rw [B_real]; exact pow_le_pow_right₀ q.one_lt_X.le (by omega)

/-- `log X ≥ log 2 ≥ 1 - 1 / 2` because `X ≥ 2`. -/
lemma half_le_log_X : 1 / 2 ≤ log q.X := by
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hX := X_ge q
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith)
  norm_num at h2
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

/-- `4096 * m ^ 50 ≤ 2 ^ m` for `m ≥ 10 ^ 100`: with `k = m / 120`,
`m ≤ 2 ^ (k + 7)`, while `50 * (k + 7) + 12 ≤ 120 * k ≤ m`. -/
lemma poly_le_two_pow {m : ℕ} (hm : 10 ^ 100 ≤ m) : 4096 * (m : ℝ) ^ 50 ≤ 2 ^ m := by
  have hm' : 10000 ≤ m := le_trans (by norm_num) hm
  have hk : m ≤ 2 ^ (m / 120 + 7) := by
    have := Nat.lt_two_pow_self (n := m / 120)
    rw [pow_add]; omega
  have h : 4096 * m ^ 50 ≤ 2 ^ m :=
    calc 4096 * m ^ 50 ≤ 2 ^ 12 * (2 ^ (m / 120 + 7)) ^ 50 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hk 50)
      _ = 2 ^ (12 + (m / 120 + 7) * 50) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h

/-- With `m = t + j`, the strike `X * 2 ^ j` is `2 ^ m`. The tail term of the fee is at most
a multiple of `m ^ 2 / m ^ 6`, and the slope term is at most a multiple of `m ^ 3 / 2 ^ m`.
Both are far below `1 / m ^ 2 ≤ 1 / ((j + 1) * (j + 2))`. -/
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
  have hpoly := poly_le_two_pow hmN
  have hy : 0 < (H q : ℝ) := by linarith [one_le_H q]
  have hS0 : (0 : ℝ) < 2 ^ m := by positivity
  have hN : (N q j : ℝ) = H q * 2 ^ m := by rw [N_real, hS]
  have hW : width q j = (H q : ℝ) ^ 2 * 2 ^ m := by
    rw [width, hN, hS]; field_simp
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h20 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have hlH : log ((H q : ℝ) ^ 2) ≤ 2 * m ^ 2 := by
    rw [H_real, Param.X_eq, ← pow_mul, ← pow_mul, Real.log_pow]
    push_cast
    calc (q.t : ℝ) * (q.t * 2) * log 2 ≤ m * (m * 2) * 1 := by gcongr
      _ = 2 * (m : ℝ) ^ 2 := by ring
  have hlH0 : 0 ≤ log ((H q : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ (one_le_H q))
  -- The two fourth roots combine: `H` cancels and `64 * J / √(2 ^ m) ≤ 1 / m ^ 24`.
  have hroot : √√(4 * (H q : ℝ) * 4 * 1) * √√(4 * J / √((H q : ℝ) ^ 2 * 2 ^ m)) ≤
      1 / (m : ℝ) ^ 6 := by
    have hs : 64 * (m : ℝ) ^ 25 ≤ √(2 ^ m) :=
      Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by ring)) hpoly)
    have hs0 : (0 : ℝ) < √(2 ^ m) := Real.sqrt_pos.mpr hS0
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity) ((2 : ℝ) ^ m), Real.sqrt_sq hy.le]
    apply sqrt_sqrt_le (by positivity)
    rw [show 4 * (H q : ℝ) * 4 * 1 * (4 * J / (H q * √(2 ^ m))) = 64 * J / √(2 ^ m) by
      field_simp; ring, div_pow, one_pow, ← pow_mul, div_le_div_iff₀ hs0 (by positivity)]
    calc 64 * J * (m : ℝ) ^ (6 * 4) ≤ 64 * m * (m : ℝ) ^ (6 * 4) := by gcongr
      _ = 64 * (m : ℝ) ^ 25 := by ring
      _ ≤ 1 * √(2 ^ m) := by rwa [one_mul]
  have heta : eta q J 4 1 (width q j) ≤ 6912000 / (m : ℝ) ^ 4 := by
    calc eta q J 4 1 (width q j) = 2304000 * (log ((H q : ℝ) ^ 2) + 1) *
          (√√(4 * (H q : ℝ) * 4 * 1) * √√(4 * J / √((H q : ℝ) ^ 2 * 2 ^ m))) := by
          rw [hW]; unfold eta scale; ring
      _ ≤ 2304000 * (2 * m ^ 2 + m ^ 2) * (1 / (m : ℝ) ^ 6) := by
          gcongr; exact one_le_pow₀ hm1
      _ = 6912000 / (m : ℝ) ^ 4 := by field_simp; ring
  have hdepth : depth 4 (width q j) (N q j) = 4 / 2 ^ m := by
    rw [depth, hW, hN]; field_simp
  have hloss : loss J 4 (width q j) (depth 4 (width q j) (N q j)) ≤ 1 / (m : ℝ) ^ 4 := by
    have hl : log (2 * 4 * width q j / (4 / 2 ^ m)) ≤ 5 * (m : ℝ) ^ 2 := by
      rw [hW, show 2 * 4 * ((H q : ℝ) ^ 2 * 2 ^ m) / (4 / 2 ^ m) =
        2 * ((H q : ℝ) ^ 2 * (2 ^ m) ^ 2) by field_simp,
        Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        ← pow_mul, Real.log_pow 2 (m * 2)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h2 hm0.le]
    have hbig : 24 * (m : ℝ) ^ 7 ≤ 2 ^ m := by
      refine le_trans ?_ hpoly
      have := pow_le_pow_right₀ hm1 (by norm_num : 7 ≤ 50)
      nlinarith [pow_pos hm0 7]
    rw [loss, hdepth]
    calc J * (4 / 2 ^ m) * (1 + log (2 * 4 * width q j / (4 / 2 ^ m)))
        ≤ J * (4 / 2 ^ m) * (6 * m ^ 2) := by
          gcongr; linarith [one_le_pow₀ (n := 2) hm1]
      _ ≤ m * (4 / 2 ^ m) * (6 * m ^ 2) := by gcongr
      _ = 24 * (m : ℝ) ^ 3 / 2 ^ m := by ring
      _ ≤ 1 / (m : ℝ) ^ 4 := by
          rw [div_le_div_iff₀ hS0 (by positivity)]
          linarith [show 24 * (m : ℝ) ^ 3 * m ^ 4 = 24 * m ^ 7 by ring]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc 4 * fee q J 4 1 (width q j) (N q j)
      ≤ 4 * (6912000 / (m : ℝ) ^ 4 + 2 * (1 / (m : ℝ) ^ 4)) := by unfold fee; gcongr
    _ = 27648008 / (m : ℝ) ^ 2 / m ^ 2 := by field_simp; ring
    _ ≤ 1e-23 / (m : ℝ) ^ 2 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ 1e-23 / ((j + 1) * (j + 2)) := by
        gcongr
        nlinarith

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
  have hs : R ^ 8 ≤ √w := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hw
  have hroot : √√(4 * (H q : ℝ) * d * b) * √√(4 * J / √w) ≤ 1 / (R * T ^ 2) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
    apply sqrt_sqrt_le (by positivity)
    rw [← mul_div_assoc, div_pow, one_pow,
      div_le_div_iff₀ ((pow_pos hR0 8).trans_le hs) (by positivity), one_mul]
    calc 4 * (H q : ℝ) * d * b * (4 * J) * (R * T ^ 2) ^ 4
        = 16 * (H q * d) * b * J * (R * T ^ 2) ^ 4 := by ring
      _ ≤ T * R * R * T * (R * T ^ 2) ^ 4 := by gcongr
      _ = (T ^ 5) ^ 2 * R ^ 6 := by ring
      _ ≤ R ^ 2 * R ^ 6 := by gcongr
      _ = R ^ 8 := by ring
      _ ≤ √w := hs
  have hc : 576000 * (log ((H q : ℝ) ^ 2) + 1) * d ≤ T * R := by
    calc _ ≤ 576000 * (3 * H q) * d := by gcongr
      _ = 1728000 * (H q * d) := by ring
      _ ≤ T * R := by gcongr
  calc eta q J d b w = 576000 * (log ((H q : ℝ) ^ 2) + 1) * d *
        (√√(4 * (H q : ℝ) * d * b) * √√(4 * J / √w)) := by
          unfold eta scale
          ring
    _ ≤ T * R * (1 / (R * T ^ 2)) :=
        mul_le_mul hc hroot (by positivity) (by positivity)
    _ = 1 / T := by field_simp

private lemma inv_X_pow_small (p : Param) {n : ℕ} (hn : n ≠ 0) :
    1 / p.X ^ n ≤ 1e-100 := by
  rw [div_le_iff₀ (pow_pos p.X_pos _)]
  linarith [X_ge p, le_self_pow₀ p.one_lt_X.le hn]

lemma eta_detect {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    eta q J 1 (B q) (f q) ≤ 1e-100 := by
  have hHB : (H q : ℝ) ≤ B q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos _) (H_dvd_B q)
  have hB : q.X ^ 5 ≤ B q :=
    (pow_le_pow_right₀ q.one_lt_X.le (by norm_num : 5 ≤ 20)).trans (X_pow_le_B q)
  have hX : 1728000 ≤ q.X := by linarith [X_ge q]
  have h := eta_le_of_width q ⟨hJ.1, hJ.2.trans (t_lt_X q).le⟩ zero_lt_one
    ((pow_pos q.X_pos 5).trans_le hB) (by rwa [mul_one]) le_rfl (f_real q).ge hX hB
  exact h.trans (by simpa using inv_X_pow_small q (n := 1) one_ne_zero)

lemma loss_detect {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    loss J 1 (f q) (2 * (h₀ q : ℝ)) ≤ 1e-100 := by
  -- At depth 2 / f the logarithm is log (f ^ 2) = 32 * log B.
  -- Bounding J and log B by B gives at most 66 / B ^ 14.
  have hB : q.X ≤ B q :=
    (le_self_pow₀ q.one_lt_X.le (by norm_num)).trans (X_pow_le_B q)
  have hB0 := q.X_pos.trans_le hB
  have hB1 := q.one_lt_X.le.trans hB
  have hJB := hJ.2.trans ((t_lt_X q).le.trans hB)
  have hJ0 := zero_lt_one.trans_le hJ.1
  have hl : 1 + log (((B q : ℝ) ^ 16) ^ 2) ≤ 33 * B q := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_le_self hB0.le]
  rw [loss, h₀_real, f_real, show 2 * 1 * (B q : ℝ) ^ 16 / (2 * (1 / (B q : ℝ) ^ 16)) =
    ((B q : ℝ) ^ 16) ^ 2 by field_simp]
  calc _ ≤ J * (2 * (1 / (B q : ℝ) ^ 16)) * (33 * B q) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ B q * (2 * (1 / (B q : ℝ) ^ 16)) * (33 * B q) := by gcongr
    _ = 66 / (B q : ℝ) ^ 14 := by
        field_simp
        norm_num
    _ ≤ 1 / (B q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hB0, one_mul]
        calc 66 * (B q : ℝ) ≤ B q * (B q : ℝ) := by
                gcongr
                linarith [X_ge q]
          _ = (B q : ℝ) ^ 2 := (sq _).symm
          _ ≤ (B q : ℝ) ^ 14 := pow_le_pow_right₀ hB1 (by norm_num)
    _ ≤ 1 / q.X := one_div_le_one_div_of_le q.X_pos hB
    _ ≤ 1e-100 := by simpa using inv_X_pow_small q (n := 1) one_ne_zero

/-- For any positive dimension and width, the logarithm in the loss is largest
at the grid depth among all depths at least that large. There its argument is
`2 * D ^ 2`, independent of the dimension and width. -/
private lemma loss_le_of_depth_le (p : Param) {J d w a : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hd : 0 < d) (hw : 0 < w) (ha : depth d w p.D ≤ a) :
    loss J d w a ≤ 2 * p.X ^ 3 * a := by
  have hX := X_ge p
  have hX0 := p.X_pos
  have hD : (0 : ℝ) < p.D := Nat.cast_pos.mpr p.D_pos
  have hdep : 0 < depth d w p.D := mul_pos hd (div_pos hw (pow_pos hD 2))
  have ha0 := hdep.trans_le ha
  have harg : 2 * d * w / a ≤ 2 * (p.D : ℝ) ^ 2 := by
    calc _ ≤ 2 * d * w / depth d w p.D := div_le_div_of_nonneg_left (by positivity) hdep ha
      _ = 2 * (p.D : ℝ) ^ 2 := by
          unfold depth
          field_simp
  have hl : log (2 * (p.D : ℝ) ^ 2) ≤ p.X ^ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [Real.log_mul two_ne_zero (pow_pos hD 2).ne', Real.log_pow, p.D_real, Real.log_pow]
    simp only [Param.B]
    push_cast
    nlinarith [Real.log_le_self hX0.le, mul_le_mul_of_nonneg_right hX hX0.le]
  have hlog := (Real.log_le_log (by positivity) harg).trans hl
  have hJ0 := zero_lt_one.trans_le hJ.1
  have hJX := hJ.2.trans (t_lt_X p).le
  calc loss J d w a ≤ J * a * (1 + p.X ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by positivity)
    _ ≤ p.X * a * (p.X ^ 2 + p.X ^ 2) := by
        gcongr
        exact one_le_pow₀ p.one_lt_X.le
    _ = 2 * p.X ^ 3 * a := by ring

/-- Both grids have `0 < d ≤ p.d` and `0 < w ≤ X ^ 2000000001`.
The denominator `D ^ 2` then leaves at least 50 powers of `X` to spare. -/
private lemma grid_bounds (p : Param) {J d w : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hd : d ∈ Set.Ioc 0 (p.d : ℝ)) (hw : w ∈ Set.Ioc 0 (p.X ^ 2000000001)) :
    0 < depth d w p.D ∧ depth d w p.D ≤ 1 / p.X ^ 50 ∧
      loss J d w (depth d w p.D) ≤ 1 / p.X ^ 40 := by
  have hX := p.one_lt_X.le
  have hX0 := p.X_pos
  have hD : (0 : ℝ) < p.D := Nat.cast_pos.mpr p.D_pos
  obtain ⟨hd0, hd⟩ := hd
  obtain ⟨hw0, hw⟩ := hw
  have hdep : depth d w p.D ≤ 1 / p.X ^ 50 := by
    rw [depth, ← mul_div_assoc, div_le_div_iff₀ (pow_pos hD 2) (pow_pos hX0 _), one_mul,
      p.D_real, ← pow_mul]
    rw [p.d_real] at hd
    calc d * w * p.X ^ 50 ≤ p.X ^ 10000 * p.X ^ 2000000001 * p.X ^ 50 := by gcongr
      _ = p.X ^ (10000 + 2000000001 + 50) := by rw [pow_add, pow_add]
      _ ≤ p.X ^ (100 * Param.B * 2) := pow_le_pow_right₀ hX (by norm_num [Param.B])
  have hpos : 0 < depth d w p.D := mul_pos hd0 (div_pos hw0 (pow_pos hD 2))
  refine ⟨hpos, hdep, ?_⟩
  calc loss J d w (depth d w p.D) ≤ 2 * p.X ^ 3 * depth d w p.D :=
        loss_le_of_depth_le p hJ hd0 hw0 le_rfl
    _ ≤ p.X * p.X ^ 3 * (1 / p.X ^ 50) := by
        gcongr
        linarith [X_ge p]
    _ = 1 / p.X ^ 46 := by field_simp
    _ ≤ 1 / p.X ^ 40 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hX (by norm_num))

lemma loss_detect_grid (p : Param) {w J : ℝ}
    (hw : w ∈ Set.Icc 1 (p.t : ℝ)) (hJ : J ∈ Set.Icc 1 (p.t : ℝ)) :
    depth 1 w p.D ∈ Set.Ioc 0 0.1 ∧ loss J 1 w (depth 1 w p.D) ≤ 1e-100 := by
  have hwX := hw.2.trans (t_lt_X p).le
  obtain ⟨hpos, hdep, hloss⟩ := grid_bounds p hJ
    ⟨zero_lt_one, Nat.one_le_cast.mpr p.d_pos⟩
    ⟨zero_lt_one.trans_le hw.1, hwX.trans (le_self_pow₀ p.one_lt_X.le (by norm_num))⟩
  exact ⟨⟨hpos, hdep.trans ((inv_X_pow_small p (by norm_num)).trans (by norm_num))⟩,
    hloss.trans (inv_X_pow_small p (by norm_num))⟩

lemma detect (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (q.t : ℝ))
    (hp : (f q : ℝ) ≤ p.t) (hp' : J ≤ p.t) :
    Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) := by
  have hw : 1 ≤ (f q : ℝ) := by exact_mod_cast NeZero.pos (f q)
  obtain ⟨grid, loss⟩ := loss_detect_grid p ⟨hw, hp⟩ ⟨hJ.1, hp'⟩
  have ha := h₀_bounds q
  have low := loss_detect q hJ
  refine ⟨hw, grid, ⟨by linarith [ha.1], by linarith [ha.2]⟩, low.trans (by norm_num),
    1e-50, by norm_num, ?_⟩
  rw [fee]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add low le_rfl) (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (eta_detect q hJ)
      (mul_le_mul_of_nonneg_left loss (by norm_num))) (by positivity))).trans ?_
  norm_num

/-- `P ^ (-c) = 1 / X ^ n` when `n = 100 * c`, since `P = X ^ 100`. -/
lemma P_rpow_neg (p : Param) {c : ℝ} (n : ℕ) (h : (n : ℝ) = 100 * c) :
    p.P ^ (-c) = 1 / p.X ^ n := by
  rw [Real.rpow_neg p.P_pos.le, one_div, Param.P, ← Real.rpow_natCast p.X 100,
    ← Real.rpow_mul p.X_pos.le, ← Real.rpow_natCast p.X n, h]
  norm_num

/-- `A0 / 2 ≤ w ≤ 2 * A0` with `A0 = X ^ (2 * 10 ^ 9)`, up to one factor of `X`. -/
lemma strike_bounds (p : Param) {w : ℝ} (hw : w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ))) :
    p.X ^ 1999999999 ≤ w ∧ w ≤ p.X ^ 2000000001 := by
  have hX := X_ge p
  have hA : (p.A0 : ℝ) = p.X ^ 1999999999 * p.X := by
    rw [p.A0_real, Param.P, ← pow_mul, ← pow_succ,
      show 100 * Param.C = 1999999999 + 1 by norm_num [Param.C]]
  have hA' : p.X ^ 2000000001 = p.A0 * p.X := by rw [hA, ← pow_succ, ← pow_succ]
  have h0 : 0 < p.X ^ 1999999999 := pow_pos p.X_pos _
  have hA0 : (0 : ℝ) < p.A0 := by rw [hA]; exact mul_pos h0 p.X_pos
  constructor
  · refine le_trans ?_ hw.1
    rw [hA]; nlinarith
  · refine hw.2.trans ?_
    rw [hA']; nlinarith

/-- For the high strike take `R = W` and `T = X ^ 40`. -/
lemma eta_high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hp : (H q : ℝ) ≤ p.t) {w : ℝ} (hw : p.X ^ 1999999999 ≤ w) :
    eta q J p.d p.W w ≤ 1 / p.X ^ 40 := by
  have hX := p.one_lt_X.le
  have h40 : p.X ≤ p.X ^ 40 := le_self_pow₀ hX (by norm_num)
  have ht := (t_lt_X p).le
  refine eta_le_of_width q ⟨hJ.1, hJ.2.trans (ht.trans h40)⟩
    (Nat.cast_pos.mpr p.d_pos) (Nat.cast_pos.mpr p.W_pos) ?_ le_rfl ?_ ?_ ?_
  · rw [p.d_real, p.W_real]
    calc (H q : ℝ) * p.X ^ 10000 ≤ p.X * p.X ^ 10000 :=
          mul_le_mul_of_nonneg_right (hp.trans ht) (pow_nonneg p.X_pos.le _)
      _ = p.X ^ (10000 + 1) := (pow_succ' _ _).symm
      _ ≤ p.X ^ 6000100 := pow_le_pow_right₀ hX (by norm_num)
  · rw [p.W_real, ← pow_mul]
    exact (pow_le_pow_right₀ hX (by norm_num : 6000100 * 16 ≤ 1999999999)).trans hw
  · linarith [X_ge p]
  · rw [p.W_real, ← pow_mul]
    exact pow_le_pow_right₀ hX (by norm_num)

/-- Apply the grid estimate at the full dimension `p.d`. -/
lemma grid_high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ)) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ p.X ^ 2000000001) :
    0 < depth p.d w p.D ∧ depth p.d w p.D ≤ 1 / p.X ^ 50 ∧
      loss J p.d w (depth p.d w p.D) ≤ 1 / p.X ^ 40 :=
  grid_bounds p hJ ⟨Nat.cast_pos.mpr p.d_pos, le_rfl⟩ ⟨hw0, hw⟩

/-- The depth `1 / X ^ 20` exceeds the grid depth, so the same logarithm bound applies. -/
lemma loss_high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ)) {w : ℝ} (hw1 : 1 ≤ w)
    (hw : w ≤ p.X ^ 2000000001) : loss J p.d w (1 / p.X ^ 20) ≤ 2 / p.X ^ 17 := by
  have hX0 := p.X_pos
  have hw0 := zero_lt_one.trans_le hw1
  have hdep : depth p.d w p.D ≤ 1 / p.X ^ 20 :=
    (grid_high p hJ hw0 hw).2.1.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ p.one_lt_X.le (by norm_num)))
  calc _ ≤ 2 * p.X ^ 3 * (1 / p.X ^ 20) :=
          loss_le_of_depth_le p hJ (Nat.cast_pos.mpr p.d_pos) hw0 hdep
    _ = 2 / p.X ^ 17 := by field_simp

/-- Take the slack `r = 1 / X ^ 20`. The first term is at most `3 * 10 ^ 21 / X ^ 17` and
the fee divided by `r` is at most `3 / X ^ 20`; the target is `1 / X ^ 10`. -/
lemma high (p : Param) {J : ℝ} (hJ : J ∈ Set.Icc 1 (p.t : ℝ))
    (hp : (H q : ℝ) ≤ p.t) {w : ℝ} (hw : w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ))) :
    Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  have hX0 := p.X_pos
  have hX1 := p.one_lt_X.le
  obtain ⟨hwl, hwu⟩ := strike_bounds p hw
  have hw1 : 1 ≤ w := (one_le_pow₀ hX1).trans hwl
  obtain ⟨hg0, hg, hgl⟩ := grid_high p hJ (by linarith) hwu
  have hl := loss_high p hJ hw1 hwu
  have he := eta_high q p hJ hp hwl
  rw [P_rpow_neg p 20 (by norm_num), P_rpow_neg p 10 (by norm_num)]
  refine ⟨hw1, ⟨hg0, hg.trans ((inv_X_pow_small p (by norm_num)).trans (by norm_num))⟩,
    ⟨by positivity, (inv_X_pow_small p (by norm_num)).trans (by norm_num)⟩, hl.trans ?_,
    1 / p.X ^ 20, by positivity, ?_⟩
  · have := inv_X_pow_small p (n := 17) (by norm_num)
    rw [show 2 / p.X ^ 17 = 2 * (1 / p.X ^ 17) by ring]; linarith
  have h20 : 1 / p.X ^ 20 ≤ 1 / p.X ^ 17 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hX1 (by norm_num))
  have hfee : fee q J p.d p.W w p.D / (1 / p.X ^ 20) ≤ 3 / p.X ^ 20 := by
    rw [div_le_iff₀ (by positivity), fee]
    calc _ ≤ 1 / p.X ^ 40 + 2 * (1 / p.X ^ 40) := by gcongr
      _ = 3 / p.X ^ 20 * (1 / p.X ^ 20) := by field_simp; ring
  calc _ ≤ (1e-21 : ℝ)⁻¹ * (2 / p.X ^ 17 + 1 / p.X ^ 17) + 3 / p.X ^ 17 := by
        refine add_le_add (by gcongr) (hfee.trans ?_)
        linarith [show 3 / p.X ^ 20 = 3 * (1 / p.X ^ 20) by ring,
          show 3 / p.X ^ 17 = 3 * (1 / p.X ^ 17) by ring]
    _ = (3e21 + 3) * (1 / p.X ^ 7) * (1 / p.X ^ 10) := by field_simp; ring
    _ ≤ 1 * (1 / p.X ^ 10) := by
        gcongr
        linarith [inv_X_pow_small p (n := 7) (by norm_num)]
    _ = 1 / p.X ^ 10 := one_mul _

lemma outer (J : ℝ) (hJ : J ∈ Set.Icc 1 (q.t : ℝ)) :
    ∀ᶠ p : Param in large,
      (∃ j, N q j = p.D) ∧
      Fits q J 1 (B q) (f q) p.D (2 * (h₀ q : ℝ)) (1e-21 / 2) ∧
      ∀ w ∈ Set.Icc (p.A0/2 : ℝ) (2*(p.A0:ℝ)),
        Fits q J p.d p.W w p.D (p.P^(-0.2:ℝ)) (p.P^(-0.1:ℝ)) := by
  have et (a : ℝ) : ∀ᶠ p : Param in large, a ≤ p.t :=
    (tendsto_natCast_atTop_atTop.comp Param.tendsto_t).eventually (eventually_ge_atTop a)
  filter_upwards [Param.tendsto_t.eventually (eventually_ge_atTop (initialExp q)),
    et (f q), et J, et (H q)] with p h₁ h₂ h₃ h₄
  refine ⟨?_, detect q p hJ h₂ h₃, fun _ => high q p ⟨hJ.1,h₃⟩ h₄⟩
  have h : initialExp q ≤ 100*Param.B*p.t :=
    h₁.trans (Nat.le_mul_of_pos_left _ (by decide))
  exact ⟨_, by rw [N_dyadic, p.D_dyadic, Nat.add_sub_of_le h]⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
