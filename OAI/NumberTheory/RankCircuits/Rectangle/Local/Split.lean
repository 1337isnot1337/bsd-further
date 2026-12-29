/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma X_in (j) : P.X j ∈ box P.pi (P.U ^ (P.e j)) := by
  obtain ⟨a,b,_,_,e⟩ := P.X_eq j
  exact mem_box.mpr ⟨a,-b,by rw [e]; ring⟩

lemma pi_in (j) : P.pi ∈ box (P.X j) (P.U ^ (P.e j)) := by
  rw [← P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _

lemma U_in (j) : P.U ^ (P.e j) ∈ box (P.X j) P.pi := by
  rw [P.box_switch (dvd_refl (P.X j))]
  exact box_right _ _

variable {j k : Shift J}

lemma e_scale (i : ℕ) (e : k.val = j.val + i) :
    P.e j = P.e k * p.val^i := by
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  apply_fun (fun n : ℕ => (n:ℝ))
  · push_cast
    apply mul_right_cancel₀ P.μ_pos.ne'
    rw [P.e_mul, mul_right_comm (P.e k:ℝ), P.e_mul,
      show -j.val = -k.val + i by omega, zpow_add₀ hp, zpow_natCast]
    ring
  · exact_mod_cast Nat.cast_injective

lemma e_anti : Antitone P.e := by
  intro j k h
  change j.val ≤ k.val at h
  rw [P.e_scale (j := j) (k.val-j.val).toNat (show k.val = _ from by omega)]
  exact Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)

/-- If the exponents have ratio r ≥ 2, the coefficient of p in u ^ e j
modulo Xi k ^ r can be taken in the maximal ideal. -/
private lemma u_power_mod_Xi {r : ℕ} (hr : 1 < r) (scale : P.e j = P.e k * r) :
    ∃ t ∈ IsLocalRing.maximalIdeal P.R, P.Xi k ^ r ∣ P.u ^ P.e j - p.val * t := by
  obtain ⟨c, d, hc, hd, hk⟩ := P.Xi_eq k
  -- Modulo Xi k ^ r, the power u ^ e j is a multiple of p.
  have swap : box (P.Xi k) (p.val : P.R) = box (P.Xi k) (P.u ^ P.e k) :=
    box_eq hc hd (by rw [← hk])
  have hu : P.u ^ P.e j ∈ box (P.Xi k ^ r) (p.val : P.R) := by
    rw [scale, pow_mul]
    have base : P.u ^ P.e k ∈ box (P.Xi k) (p.val : P.R) := by
      rw [swap]
      exact box_right _ _
    simpa only [pow_one] using box_pow base (Nat.le_refl (r + 1))
  obtain ⟨s, t, ht⟩ := mem_box.mp hu
  -- Reduce modulo (u, p²) and cancel p. Since r ≥ 2, t lies in (u, p).
  have small : t ∈ IsLocalRing.maximalIdeal P.R := by
    rw [P.maximal]
    change t ∈ box (p.val : P.R) P.u
    rw [box_comm, ← P.baseBi.symm.box_cancel]
    have power : P.Xi k ^ r ∈ box P.u ((p.val : P.R) * p.val) := by
      rw [← sq, ← pow_one P.u]
      refine box_pow ?_ (by omega)
      rw [hk]
      exact sub_mem (box_of_dvd_right _ (dvd_mul_right ..))
        (box_of_dvd _ ((dvd_pow_self _ (P.e_pos k).ne').trans (dvd_mul_right ..)))
    rw [← (sub_eq_iff_eq_add'.mpr ht)]
    exact sub_mem (box_of_dvd _ (dvd_pow_self _ (P.e_pos j).ne'))
      (Ideal.mul_mem_right _ _ power)
  exact ⟨t, small, s, sub_eq_iff_eq_add.mpr ht⟩

/-- On a fat high shift, low factor measured in powers of p. -/
lemma box_hi (h : j < k) (N : ℕ) (hn : P.e k * N ≤ P.e j) :
    box (P.X k ^ N) (P.X j) = box (P.X k ^ N) P.pi := by
  change j.val < k.val at h
  let r := p.val ^ (k.val - j.val).toNat
  have hr : 1 < r := one_lt_pow₀ p.property.one_lt (by omega)
  have scale : P.e j = P.e k * r := P.e_scale (k.val - j.val).toNat (by omega)
  have le : N ≤ r := le_of_mul_le_mul_left (hn.trans_eq scale) (P.e_pos k)
  obtain ⟨a, b, ha, _, hj⟩ := P.Xi_eq j
  obtain ⟨t, small, s, ht⟩ := P.u_power_mod_Xi hr scale
  have unit : IsUnit (a - t * b) := by
    have hu : IsUnit (a - t * b + t * b) := by rwa [sub_add_cancel]
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_right
      ((IsLocalRing.maximalIdeal P.R).mul_mem_right b small)
  refine box_eq isUnit_one (unit.map (Over.ofL K)) ?_
  have div : P.Xi k ^ r ∣ P.Xi j - p.val * (a - t * b) := by
    refine ⟨-(s * b), ?_⟩
    rw [hj]
    linear_combination -b * ht
  simpa only [mul_one, map_pow, map_sub, map_mul, map_natCast] using
    map_dvd (Over.ofL K) ((pow_dvd_pow _ le).trans div)

/-- On the low shift, high factor measured in powers of u. -/
lemma box_lo (h : j < k) :
    box (P.X j) (P.X k) = box (P.X j) (P.U ^ (P.e k)) := by
  have high := P.box_hi h 1 (by simpa using P.e_anti h.le)
  rw [pow_one] at high
  apply le_antisymm
  · have hp := box_mono (dvd_refl (P.X j)) (pow_dvd_pow P.U (P.e_anti h.le)) (P.pi_in j)
    exact box_le (box_left _ _) (box_le hp (box_right _ _) (P.X_in k))
  · apply box_le (box_left _ _)
    rw [box_comm, high]
    exact P.U_in k

lemma mult_X_X [IsGalois ℚ K] (h : j < k) :
    mult (P.X j) (P.X k) = P.q ^ (Module.finrank ℚ K * P.e k) := by
  rw [mult, P.box_lo h, ← mult, (P.X_U j).mult_pow, P.mult_X_U, pow_mul]

end OAI.NumberTheory.RankCircuits.WPrism
