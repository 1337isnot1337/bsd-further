/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.W.Depth

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A
local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)

lemma ghost_head_unit (t : Ainf p) (i) :
    ‖ghost i t‖ = 1 ↔ ‖ghost i (head t)‖ = 1 := by
  have d := (ghost_head_le t i).trans_lt (inv_lt_one_of_one_lt₀ (q_gt p))
  have balls : Metric.ball (ghost i (head t)) 1 = Metric.ball (ghost i t) 1 :=
    IsUltrametricDist.ball_eq_of_mem (by rwa [Metric.mem_ball, dist_eq_norm_sub])
  -- Both norms are at most one. Test whether the open balls contain zero.
  simpa only [Metric.mem_ball, dist_zero_left, lt_iff_le_and_ne, norm_ghost_le,
    true_and, ne_eq, not_iff_not] using Set.ext_iff.mp balls.symm 0

/-- Divide modulo p by dividing the Teichmüller representatives. -/
private lemma lift_head_div (t : Ainf p) (x : W p A)
    (h : ‖ghost 0 (head x)‖ ≤ ‖ghost 0 (head t)‖) :
    ∃ y, pW ∣ x - scalar A t * y := by
  obtain ⟨y, hy, he⟩ := teich_div (head_teich t) (head_teich x) h
  have hd := head_dvd (scalar A t * y)
  rw [head_mul, head_scalar, hy.head, ← he] at hd
  exact ⟨y, by simpa using dvd_sub (head_dvd x) hd⟩

/-- At precision one the scalar bound is a divisibility test on the head. -/
private lemma high_iff_mem_pair {t : Ainf p} {h : ℝ} (ht : IsTeich t)
    (hh : ‖ghost 0 t‖ = exp (-h)) (x : W p A) :
    High h x ↔ x ∈ Ideal.span {scalar A t, pW} := by
  rw [High, ← hh, Ideal.mem_span_pair]
  constructor
  · intro hx
    obtain ⟨y, z, hz⟩ := lift_head_div t x (by rwa [ht.head])
    refine ⟨y, z, ?_⟩
    rw [mul_comm y, mul_comm z]
    exact (sub_eq_iff_eq_add'.mp hz).symm
  · rintro ⟨y, z, rfl⟩
    have hd : pW ∣ y * scalar A t + z * pW - y * scalar A t := by
      rw [add_sub_cancel_left]
      exact dvd_mul_left _ _
    rw [head_congr hd, head_mul, ht.scalar.head, map_mul, ghost_scalar,
      mul_comm, ← Algebra.smul_def, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)

private lemma teich_ne_zero_of_height {t : Ainf p} {c : ℝ}
    (he : ‖ghost 0 t‖ = exp (-c)) : t ≠ 0 := by
  rintro rfl
  rw [map_zero, norm_zero] at he
  exact (exp_pos _).ne he

/-- Intersect the scalar ideals at all attained heights strictly below h.
The height h itself need not occur as the height of any scalar. -/
lemma depth_inter {k : ℕ} {h : ℝ} {x : W p A} :
    Deep k h x ↔ ∀ c : ℝ, c < h → ∀ t : Ainf p, IsTeich t →
      ‖ghost 0 t‖ = exp (-c) → x ∈ Ideal.span {scalar A t, pW ^ k} := by
  have atHeight {c : ℝ} {t : Ainf p} (ht : IsTeich t) (he : ‖ghost 0 t‖ = exp (-c)) :
      Deep k c x ↔ x ∈ Ideal.span {scalar A t, pW ^ k} := by
    rw [deep_iff, scalar_digits ht (teich_ne_zero_of_height he)]
    simp only [high_iff_mem_pair ht he]
  constructor
  · intro hx c hc t ht he
    exact (atHeight ht he).mp (hx.mono hc.le)
  · intro hx
    apply deep_of_lt
    intro g hg
    rcases le_or_gt g 0 with hg0 | hg0
    · exact deep_nonpos hg0
    obtain ⟨c, hgc, hch, t, ht, he⟩ := exists_teich_between p hg0.le hg
    exact ((atHeight ht he).mpr (hx c hch t ht he)).mono hgc.le

/-- Multiplication by p^m shifts the precision by exactly m at every height. -/
lemma depth_p {k : ℕ} {h : ℝ} {x : W p A} (m : ℕ) :
    Deep (k + m) h (pW ^ m * x) ↔ Deep k h x := by
  rw [depth_inter, depth_inter]
  refine forall_congr' fun c => forall_congr' fun _ => forall_congr' fun t => ?_
  refine forall_congr' fun ht => forall_congr' fun he => ?_
  have hn : head t ≠ 0 := by
    rw [ht.head]
    exact teich_ne_zero_of_height he
  exact cancel_pair_pow (p_cancel_scalar t hn) k m x

private lemma unit_ghost_zero (t : Ainf p) (h : ‖ghost 0 t‖ = 1) : IsUnit t := by
  rw [ghost_head_unit] at h
  obtain ⟨y, hy⟩ := lift_head_div t (1 : Ainf p) (by
    rw [h]
    exact norm_ghost_le ..)
  rw [scalar_self] at hy
  exact isUnit_of_mul_isUnit_left (show IsUnit (t * y) by
    simpa using unit_one_add (dvd_sub_comm.mp hy))

lemma unit_ghost (t : Ainf p) (i) : IsUnit t ↔ ‖ghost i t‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp h
    refine le_antisymm (norm_ghost_le _ _) ?_
    calc
      _ = ‖ghost i t‖ * ‖ghost i y‖ := by rw [← norm_mul, ← map_mul,e,map_one,norm_one]
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (norm_ghost_le ..)
  · intro h
    simpa using (unit_ghost_zero (phi i t) (by simpa)).map (phi i).symm

lemma scalar_regular_head (t : Ainf p) (ht : head t ≠ 0) : IsRegular (scalar A t) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply sub_eq_zero.mp
  beta_reduce at h
  exact separated _ fun n => scalar_cancel_p t ht _ _ (by simp [mul_sub,h])

private lemma peel (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : q⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) (hx : ghost 0 x = 0) :
    ∃ y z, ghost 0 z = 0 ∧ x = scalar A t * y + pW*z := by
  have h : ‖ghost 0 (head x)‖ ≤ q⁻¹ := by simpa [hx] using ghost_head_le x 0
  obtain ⟨y, z, hz⟩ := lift_head_div t x (h.trans hne)
  refine ⟨y,z,?_,sub_eq_iff_eq_add'.mp hz⟩
  apply (p_unit_alg p A).mul_right_inj.mp
  simpa [hx,ht] using congrArg (ghost 0) hz.symm

lemma generator_zero (t : Ainf p) (ht : ghost 0 t = 0)
    (hne : q⁻¹ ≤ ‖ghost 0 (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost 0 x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩; simp [ht]
  intro hx
  have hn : head t ≠ 0 := by
    intro e
    simp [e] at hne
    exact p.prop.ne_zero hne
  have approx (n : ℕ) : ∃ y, pW^n ∣ x - scalar A t * y := by
    induction n generalizing x with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,z,hz,rfl⟩ := peel t ht hne x hx
      obtain ⟨w,a,ha⟩ := ih z hz
      exact ⟨y+pW*w,a, by rw [pow_succ]; linear_combination pW*ha⟩
  choose f hf using approx
  obtain ⟨y,hy⟩ := complete f (by
    intro n
    apply scalar_cancel_p t hn
    rw [mul_sub]
    simpa using dvd_sub (hf n) ((pow_dvd_pow pW n.le_succ).trans (hf (n+1))))
  refine ⟨y, sub_eq_zero.mp (separated _ fun n => ?_)⟩
  rw [← sub_add_sub_cancel _ (scalar A t * f n)]
  refine dvd_add (hf n) ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_sub_comm.mpr (hy n)) _

lemma generator (j : ℤ) (t : Ainf p) (ht : ghost j t = 0)
    (hne : q⁻¹ ≤ ‖ghost j (head t)‖)
    (x : W p A) :
    scalar A t ∣ x ↔ ghost j x = 0 := by
  have h := generator_zero (phi j t) (by simpa) (by simpa) (phi j x)
  rw [← phi_scalar, ghost_phi, zero_add] at h
  rw [← h]
  exact ⟨map_dvd _, fun h' => by simpa using map_dvd (phi j).symm h'⟩

lemma xi_ghost_zero (p : Nat.Primes) : ghost 0 (xi p) = 0 := by
  simp [xi, (pflat_spec p).2]

lemma head_neg_xi (p : Nat.Primes) : head (-xi p) = pflat p :=
  head_eq (pflat_spec p).1 (by simp [xi])

lemma xi_regular : IsRegular (scalar A (xi p)) := by
  apply scalar_regular_head
  intro h
  have : pflat p = 0 := by rwa [← head_neg_xi, head_eq_zero, dvd_neg, ← head_eq_zero]
  have h' := (pflat_spec p).2
  rw [this, map_zero] at h'
  exact (p_unit p).ne_zero h'.symm

lemma xi_dvd (x : W p A) : scalar A (xi p) ∣ x ↔ ghost 0 x = 0 := by
  rw [← neg_dvd, ← map_neg]
  exact generator_zero _ (by simp [xi_ghost_zero])
    (by rw [head_neg_xi, (pflat_spec p).2, cp_norm_p]) x

lemma xi_ghost_ne {j : ℤ} (hj : j ≠ 0) : ghost j (xi p) ≠ 0 := by
  obtain ⟨ht,h⟩ := pflat_spec p
  have hh : ‖ghost 0 (pflat p)‖ = exp (-log q) := by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]
  intro he
  rw [xi, map_sub, map_natCast, sub_eq_zero] at he
  have hhj := ht.ghost_norm hh j
  rw [h, he, hhj, exp_eq_exp, neg_inj] at hh
  have e : q^j = q^(0:ℤ) :=
    mul_right_cancel₀ (log_pos p).ne' (by simpa)
  exact hj ((zpow_right_strictMono₀ (q_gt p)).injective e)

end OAI.NumberTheory.RankCircuits.W
