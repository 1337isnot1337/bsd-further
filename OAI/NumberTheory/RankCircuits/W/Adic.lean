/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.AdicCancellation
public import OAI.NumberTheory.RankCircuits.WBase
public import OAI.NumberTheory.RankCircuits.Place.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A
local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)

lemma q_gt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
lemma q_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := one_pos.trans (q_gt p)
lemma log_pos (p : Nat.Primes) : 0 < log (p.val : ℝ) := Real.log_pos (q_gt p)

lemma regular : IsRegular pW := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  ext i
  exact (p_unit_alg p A).mul_right_inj.mp (by simpa using congrArg (ghost i) h)

omit [WBase A] in
lemma norm_p_mul (x : A) :
    ‖(p.val : A) * x‖ = q⁻¹ * ‖x‖ := by
  rw [← map_natCast (algebraMap (Cp p) A), ← Algebra.smul_def, norm_smul, cp_norm_p]

lemma norm_ghost_le_of_dvd {x : W p A} {n : ℕ} (h : pW ^ n ∣ x) (i : ℤ) :
    ‖ghost i x‖ ≤ q⁻¹ ^ n := by
  obtain ⟨y,rfl⟩ := h
  rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap (Cp p) A), ← map_pow,
    ← Algebra.smul_def, norm_smul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)

lemma inv_pow_tendsto (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p.val : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (q_gt p))

lemma separated (x : W p A) (h : ∀ n : ℕ, pW ^ n ∣ x) : x = 0 := by
  ext i
  rw [map_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (inv_pow_tendsto p) fun n => norm_ghost_le_of_dvd (h n) i

omit [WBase A] in
private lemma continuous_delta : Continuous (delta p (A := A)) := by
  unfold delta
  refine continuous_pi fun i => ?_
  show Continuous fun x : ℤ → A => (p.val : Cp p)⁻¹ • (x i - x (i + -1)^ p.val)
  fun_prop

private lemma ghost_limit (f : ℕ → W p A)
    (hf : ∀ n : ℕ, pW ^ n ∣ f (n+1) - f n) :
    ∃ x : W p A, ∀ i, Tendsto (fun n => ghost i (f n)) atTop (𝓝 (ghost i x)) := by
  have h (i : ℤ) : CauchySeq fun n => ghost i (f n) := by
    apply cauchySeq_of_le_geometric q⁻¹ 1 (inv_lt_one_of_one_lt₀ (q_gt p))
    intro n
    rw [dist_comm, dist_eq_norm_sub, ← map_sub, one_mul]
    exact norm_ghost_le_of_dvd (hf n) _
  choose x hx using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => seq (f n)) atTop (𝓝 x) := by
    simpa only [tendsto_pi_nhds, ← ghost_eq] using hx
  have hv (n : ℕ) : Valid p n x := by
    intro i hi j
    have hd := ((continuous_apply j).comp (continuous_delta (p:=p) (A:=A) |>.iterate i)).norm
    exact le_of_tendsto' ((hd.tendsto x).comp ht) fun m => valid (f m) n i hi j
  exact ⟨mk x hv, by simpa using hx⟩

lemma complete (f : ℕ → W p A)
    (hf : ∀ n : ℕ, pW ^ n ∣ f (n+1) - f n) :
    ∃ x, ∀ n : ℕ, pW ^ n ∣ x - f n := by
  obtain ⟨x,hx⟩ := ghost_limit f hf
  refine ⟨x,fun n => ?_⟩
  have hd (m : ℕ) : pW ^ n ∣ f (n+m) - f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (f (n+m))]
      exact dvd_add ((pow_dvd_pow pW (Nat.le_add_right n m)).trans (hf _)) ih
  choose g hg using hd
  obtain ⟨y,hy⟩ := ghost_limit g (by
    intro m
    obtain ⟨a,ha⟩ := hf (n+m)
    refine ⟨a, (regular.pow n).left ?_⟩
    beta_reduce
    rw [mul_sub, ← hg, ← hg, sub_sub_sub_cancel_right,
      ← mul_assoc, ← pow_add]
    exact ha)
  refine ⟨y, ?_⟩
  ext i
  rw [map_sub, map_mul]
  have ht : Tendsto (fun m => n+m) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  apply tendsto_nhds_unique (((hx i).comp ht).sub_const _)
  apply ((hy i).const_mul (ghost i (pW ^ n))).congr'
  filter_upwards with m
  rw [← map_mul, ← hg, map_sub]
  rfl

/-- Lift solution modulo p along a map that contracts on fibers. -/
lemma fixed (F : W p A → W p A)
    (hF : ∀ (x y) (n : ℕ), pW ^ (n+1) ∣ x-y → pW ^ (n+1+1) ∣ F x - F y)
    (x : W p A) (hx : pW ∣ F x - x) :
    ∃ y, F y = y ∧ pW ∣ y - x := by
  have h (n : ℕ) : pW ^ (n+1) ∣ F (F^[n] x) - F^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF _ _ _ ih
  obtain ⟨y,hy⟩ := complete (fun n => F^[n] x) (by
    intro n
    rw [Function.iterate_succ_apply']
    exact (pow_dvd_pow _ n.le_succ).trans (h n))

  refine ⟨y, sub_eq_zero.mp (separated _ ?_), ?_⟩
  · intro n
    refine (pow_dvd_pow _ (Nat.le_add_right n 2)).trans ?_
    have e := hF _ _ _ (hy (n+1))
    have e' := hy (n+1+1)
    rw [Function.iterate_succ_apply'] at e'
    simpa using dvd_sub e e'
  · rw [← sub_add_sub_cancel _ (F x)]
    exact dvd_add (by simpa using hy 1) hx

lemma unit_one_add {x : W p A} (h : pW ∣ x) : IsUnit (1 + x) := by
  obtain ⟨y,e,_⟩ := fixed (fun y => 1 - x*y) (by
    intro a b n hn
    rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub a, pow_succ']
    exact mul_dvd_mul h (dvd_neg.mpr hn))
    1 (by simpa using h)
  exact isUnit_iff_exists_inv.mpr ⟨y, by rw [add_mul, one_mul]; linear_combination -e⟩

@[simp] lemma D_zero : D (0 : W p A) = 0 := by
  apply seq_inj
  rw [seq_D, map_zero, delta_zero]

lemma D_add (x y : W p A) :
    D (x + y) = D x + D y -
      phi (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : W p A)) := by
  apply seq_inj
  simp [seq_D, delta_add, seq_phi]

lemma D_mul (x y : W p A) :
    D (x * y) = D x * y + phi (-1) x ^ p.val * D y := by
  apply seq_inj
  simp [seq_D, delta_mul, seq_phi]

@[simp] lemma D_phi (x : W p A) (i : ℤ) :
    D (phi i x) = phi i (D x) := by
  apply seq_inj
  simp only [seq_D, seq_phi, delta_shift]

@[simp] lemma phi_zero (x : W p A) : phi 0 x = x := by ext; simp

lemma phi_phi (x : W p A) (i j : ℤ) : phi i (phi j x) = phi (i+j) x := by
  ext; simp [add_assoc]

lemma D_p_mul (x : W p A) :
    D (pW * x) = x - pW ^ (p.val-1) * phi (-1) x ^ p.val := by
  apply regular.left
  beta_reduce
  rw [D_spec, map_mul, map_natCast, mul_pow, mul_sub, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel p.prop.pos]

lemma IsTeich.iff {x : W p A} :
    IsTeich x ↔ phi (-1) x ^ p.val = x := by
  rw [IsTeich, ← regular.left.eq_iff, mul_zero, D_spec, sub_eq_zero]
  exact eq_comm

lemma IsTeich.ghost {x : W p A} (h : IsTeich x) (i : ℤ) :
    W.ghost (i+1) x = W.ghost i x ^ p.val := by
  simpa using congrArg (W.ghost (i+1)) (iff.mp h).symm

lemma IsTeich.D_mul {x : W p A} (h : IsTeich x) (y : W p A) :
    D (x*y) = x * D y := by
  rw [W.D_mul, iff.mp h, h, zero_mul, zero_add]

lemma IsTeich.phi {x : W p A} (h : IsTeich x) (i : ℤ) : IsTeich (phi i x) := by
  rw [IsTeich, D_phi, h, map_zero]

lemma IsTeich.zero : IsTeich (0 : W p A) := D_zero
lemma IsTeich.one : IsTeich (1 : W p A) := by simp [iff]

lemma IsTeich.mul {x y : W p A} (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x*y) := by
  rw [IsTeich, hx.D_mul, hy, mul_zero]

lemma IsTeich.power {x : W p A} (h : IsTeich x) (n : ℕ) : IsTeich (x ^ n) :=
  Submonoid.pow_mem ⟨⟨{x | IsTeich x}, IsTeich.mul⟩, IsTeich.one⟩ h n

lemma phi_scalar (x : Ainf p) (i : ℤ) :
    phi i (scalar A x) = scalar A (phi i x) := by ext; simp

lemma IsTeich.scalar {x : Ainf p} (h : IsTeich x) : IsTeich (scalar A x) := by
  rw [iff, phi_scalar, ← map_pow, iff.mp h]

/-- Raising to the p-th power gains one power of p when the inputs agree modulo p. -/
lemma dvd_pow_sub_pow_succ {R : Type*} [CommRing R] {x y : R} {n : ℕ}
    (h₁ : (p.val : R) ∣ x - y) (hn : (p.val : R) ^ n ∣ x - y) :
    (p.val : R) ^ (n + 1) ∣ x ^ p.val - y ^ p.val := by
  nth_rw 1 [← sub_add_cancel x y]
  apply p.prop.dvd_add_pow_sub_pow_of_dvd
  · -- The pure power contains at least two factors of the difference.
    refine dvd_trans ?_ (pow_dvd_pow (x - y) p.prop.two_le)
    rw [pow_succ, sq]
    exact mul_dvd_mul hn h₁
  · rw [pow_succ']
    exact mul_dvd_mul_left _ hn

private lemma contract (x y : W p A) (n : ℕ) (h : pW ^ (n+1) ∣ x-y) :
    pW ^ (n+1+1) ∣ phi (-1) x ^ p.val - phi (-1) y ^ p.val := by
  have hp := (dvd_pow_self pW n.succ_ne_zero).trans h
  simpa using map_dvd (phi (-1)) (dvd_pow_sub_pow_succ (p := p) hp h)

/-- Two Witt elements agree modulo p^k precisely when their first k
arithmetic differentials agree modulo p, starting with the elements themselves. -/
lemma dvd_sub_digits (k : ℕ) (x y : W p A) :
    pW ^ k ∣ x - y ↔ ∀ i < k, pW ∣ D^[i] x - D^[i] y := by
  apply dvd_sub_iff_digits D regular.left
  intro n v w hvw
  rw [D_spec, D_spec, sub_sub_cancel, sub_sub_cancel]
  exact contract v w n hvw

private lemma exists_head (x : W p A) : ∃ y, IsTeich y ∧ pW ∣ x - y := by
  obtain ⟨y,e,h⟩ := fixed _ contract x
    (dvd_sub_comm.mpr (by rw [← D_spec]; simp))
  exact ⟨y, IsTeich.iff.mpr e, dvd_sub_comm.mpr h⟩

def head (x : W p A) := (exists_head x).choose

lemma head_teich (x : W p A) : IsTeich (head x) := (exists_head x).choose_spec.1

lemma head_dvd (x : W p A) : pW ∣ x - head x := (exists_head x).choose_spec.2

lemma IsTeich.eq {x y : W p A} (hx : IsTeich x) (hy : IsTeich y)
    (h : pW ∣ x-y) : x = y := by
  apply sub_eq_zero.mp
  apply separated
  intro k
  refine (dvd_sub_digits k x y).mpr ?_
  rintro (_ | i) _
  · exact h
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hx, hy, sub_self]
    exact dvd_zero _

lemma head_eq {x y : W p A} (hy : IsTeich y) (h : pW ∣ x-y) : head x = y :=
  (head_teich x).eq hy ((sub_add_sub_cancel _ x _) ▸
    dvd_add (dvd_sub_comm.mpr (head_dvd _)) h)

lemma IsTeich.head {x : W p A} (h : IsTeich x) : W.head x = x := head_eq h (by simp)

@[simp] lemma head_zero : head (0 : W p A) = 0 := IsTeich.zero.head

@[simp] lemma head_mul (x y : W p A) : head (x*y) = head x * head y := by
  apply head_eq ((head_teich x).mul (head_teich y))
  rw [← sub_add_sub_cancel _ (x * head y), ← mul_sub, ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right (head_dvd _) _) (dvd_mul_of_dvd_left (head_dvd _) _)

lemma head_eq_zero {x : W p A} : head x = 0 ↔ pW ∣ x := by
  constructor
  · intro h
    simpa [h] using head_dvd x
  · exact fun h => head_eq .zero (by simpa)

@[simp] lemma head_phi (i) (x : W p A) : head (phi i x) = phi i (head x) :=
  head_eq ((head_teich x).phi i) (by simpa using map_dvd (phi i) (head_dvd x))

lemma head_congr {x y : W p A} (h : pW ∣ x-y) : head x = head y :=
  head_eq (head_teich y) ((sub_add_sub_cancel x y (head y)) ▸ dvd_add h (head_dvd y))

lemma head_scalar (t : Ainf p) : head (scalar A t) = scalar A (head t) :=
  head_eq (head_teich t).scalar (by simpa using map_dvd (scalar A) (head_dvd t))

lemma ghost_head_le (x : W p A) (i) :
    ‖ghost i x - ghost i (head x)‖ ≤ q⁻¹ := by
  rw [← map_sub]
  simpa using norm_ghost_le_of_dvd (n:=1) (x:=x-head x) (by simpa using head_dvd x) i

/-- The norm at ghost index zero determines all Teichmüller ghost norms. -/
lemma IsTeich.ghost_norm_rpow {x : W p A} (hx : IsTeich x) (j : ℤ) :
    ‖W.ghost j x‖ = ‖W.ghost 0 x‖ ^ (q ^ j : ℝ) := by
  -- Both sides are raised to the p-th power when the index increases by one.
  have periodic : Function.Periodic
      (fun i : ℤ => ‖W.ghost i x‖ = ‖W.ghost 0 x‖ ^ (q ^ i : ℝ)) 1 := by
    intro i
    dsimp only
    rw [hx.ghost, WBase.norm_pow _ _ p.prop.ne_zero, zpow_add_one₀ (q_pos p).ne',
      Real.rpow_mul_natCast (norm_nonneg _)]
    exact propext (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      p.prop.ne_zero)
  simpa using (periodic.int_mul_eq j).mpr (by simp)

lemma IsTeich.eq_zero_of_ghost {x : W p A} (h : IsTeich x) (i : ℤ) (hi : W.ghost i x = 0) :
    x = 0 := by
  have hz := congrArg norm hi
  rw [h.ghost_norm_rpow, norm_zero, Real.rpow_eq_zero (norm_nonneg _)
    (zpow_pos (q_pos p) i).ne'] at hz
  ext j
  rw [map_zero, ← norm_eq_zero, h.ghost_norm_rpow, hz, Real.zero_rpow (zpow_pos (q_pos p) j).ne']

lemma teich_div {t : Ainf p} {x : W p A} (ht : IsTeich t) (hx : IsTeich x)
    (h : ‖ghost 0 x‖ ≤ ‖ghost 0 t‖) :
    ∃ y, IsTeich y ∧ x = scalar A t * y := by
  by_cases ht0 : t = 0
  · exact ⟨0,.zero, by rw [mul_zero]; exact hx.eq_zero_of_ghost 0 (by simpa [ht0] using h)⟩

  have hne i : ghost i t ≠ 0 := fun h => ht0 (ht.eq_zero_of_ghost i h)
  obtain ⟨y,hy,e⟩ := Teich_exists_of_seq (p:=p)
    (fun i => (ghost i t)⁻¹ • ghost i x)
    (by intro i; rw [ht.ghost, hx.ghost, ← inv_pow, smul_pow])
    (by rw [norm_smul, norm_inv]; exact (inv_mul_le_one₀ (norm_pos_iff.mpr (hne _))).mpr h)
  refine ⟨y,hy,?_⟩
  ext i
  rw [map_mul, ghost_scalar, ← Algebra.smul_def, ghost_eq i y, e]
  exact (smul_inv_smul₀ (hne i) _).symm

/-- Cancellation modulo a regular element lifts to every power of that element. -/
lemma cancel_mod_pow {R : Type*} [CommMonoid R] {a b : R} (ha : IsLeftRegular a)
    (cancel : ∀ x, a ∣ b * x → a ∣ x) (n : ℕ) {x : R} (h : a ^ n ∣ b * x) :
    a ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := cancel x ((dvd_pow_self _ n.succ_ne_zero).trans h)
    rw [mul_left_comm, pow_succ', ha.dvd_cancel_left] at h
    rw [pow_succ', ha.dvd_cancel_left]
    exact ih h

lemma scalar_cancel_p (t : Ainf p) (ht : head t ≠ 0) (x : W p A)
    (n : ℕ) (h : pW^n ∣ scalar A t * x) : pW^n ∣ x := by
  refine cancel_mod_pow regular.left ?_ n h
  intro y hy
  have he := head_eq_zero.mpr hy
  rw [head_mul, head_scalar] at he
  have hg := congrArg (ghost 0) he
  rw [map_mul, ghost_scalar, map_zero] at hg
  have hu : IsUnit (ghost 0 (head t)) :=
    isUnit_iff_ne_zero.mpr fun e => ht ((head_teich t).eq_zero_of_ghost 0 e)
  apply head_eq_zero.mp
  apply (head_teich y).eq_zero_of_ghost 0
  exact (hu.map (algebraMap _ A)).mul_right_eq_zero.mp hg

/-- Reverse scalar cancellation modulo p using regularity of p. -/
lemma p_cancel_scalar (t : Ainf p) (ht : head t ≠ 0) :
    ∀ x : W p A, scalar A t ∣ pW * x → scalar A t ∣ x := by
  apply cancel_mod_swap regular.left
  intro x
  simpa only [pow_one] using scalar_cancel_p t ht x 1

/-- The shifted p-th power fixes the scalar and contracts the error. -/
private lemma scalar_gain {t : Ainf p} (ht : IsTeich t) (n : ℕ) (x : W p A)
    (hx : x ∈ Ideal.span {scalar A t, pW ^ (n + 1)}) :
    x - pW * D x ∈ Ideal.span {scalar A t, pW ^ (n + 2)} := by
  obtain ⟨z, w, e⟩ := Ideal.mem_span_pair.mp hx
  have hd : pW ^ (n + 1) ∣ x - z * scalar A t := by
    refine ⟨w, ?_⟩
    rw [← e, add_sub_cancel_left, mul_comm]
  obtain ⟨v, hv⟩ := contract x (z * scalar A t) n hd
  rw [map_mul, mul_pow, IsTeich.iff.mp ht.scalar] at hv
  rw [D_spec, sub_sub_cancel]
  refine Ideal.mem_span_pair.mpr ⟨phi (-1) z ^ p.val, v, ?_⟩
  rw [mul_comm v]
  exact (sub_eq_iff_eq_add'.mp hv).symm

/-- At every precision, membership in the scalar ideal modulo p^k is
detected by reducing each of the first k differentials modulo p. -/
lemma scalar_digits {t : Ainf p} (ht : IsTeich t) (hne : t ≠ 0) (k : ℕ) (x : W p A) :
    x ∈ Ideal.span {scalar A t, pW ^ k} ↔
      ∀ i < k, D^[i] x ∈ Ideal.span {scalar A t, pW} := by
  have hn : head t ≠ 0 := by rwa [ht.head]
  exact digits_iff D id (p_cancel_scalar t hn) (scalar_gain ht) k x

end OAI.NumberTheory.RankCircuits.W
