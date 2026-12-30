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

lemma e_strictAnti : StrictAnti P.e := by
  intro j k h
  change j.val < k.val at h
  rw [P.e_scale (j := j) (k.val - j.val).toNat (show k.val = _ from by omega)]
  exact lt_mul_of_one_lt_right (P.e_pos k) (one_lt_pow₀ p.property.one_lt (by omega))

lemma e_anti : Antitone P.e := P.e_strictAnti.antitone

/-- On the low shift, high factor measured in powers of u. -/
lemma box_lo (h : j < k) :
    box (P.X j) (P.X k) = box (P.X j) (P.U ^ (P.e k)) := by
  obtain ⟨a, b, ha, _, hj⟩ := P.Xi_eq j
  obtain ⟨c, d, _, hd, hk⟩ := P.Xi_eq k
  -- Eliminate p. The extra power of u leaves a unit after factoring out u ^ e k.
  have lt := P.e_strictAnti h
  let t := P.u ^ (P.e j - P.e k) * (b * c)
  have unit : IsUnit (a * d - t) := by
    have extra : P.u ∣ t := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt lt).ne') _
    have small : ¬ IsUnit t := fun ht => P.u_prime.not_isUnit (isUnit_of_dvd_unit extra ht)
    have sum : IsUnit (a * d - t + t) := by
      rw [sub_add_cancel]
      exact ha.mul hd
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add sum).resolve_right small
  have div : P.Xi j ∣ P.Xi k * (-a) - P.u ^ P.e k * (a * d - t) := by
    refine ⟨-c, ?_⟩
    have factor : P.u ^ P.e j = P.u ^ P.e k * P.u ^ (P.e j - P.e k) := by
      rw [← pow_add, Nat.add_sub_of_le lt.le]
    rw [hj, hk, factor]
    unfold t
    ring
  apply box_eq (ha.neg.map (Over.ofL K)) (unit.map (Over.ofL K))
  simpa only [map_sub, map_mul, map_pow] using map_dvd (Over.ofL K) div

/-- On a fat high shift, low factor measured in powers of p. -/
lemma box_hi (h : j < k) (N : ℕ) (hn : P.e k * N ≤ P.e j) :
    box (P.X k ^ N) (P.X j) = box (P.X k ^ N) P.pi := by
  -- Both ideals contain U ^ e j, so the equation for X j exchanges X j and p.
  have power {y : P.T} (hy : P.U ^ P.e k ∈ box (P.X k) y) :
      P.U ^ P.e j ∈ box (P.X k ^ N) y := by
    apply Ideal.mem_of_dvd _ (pow_dvd_pow P.U hn)
    rw [pow_mul]
    simpa only [pow_one] using box_pow hy (Nat.le_refl (N + 1))
  apply le_antisymm
  · apply box_le (box_left _ _)
    exact box_le (box_right _ _) (power (P.U_in k)) (P.X_in j)
  · apply box_le (box_left _ _)
    have hu : P.U ^ P.e k ∈ box (P.X k) (P.X j) := by
      rw [box_comm, P.box_lo h]
      exact box_right _ _
    exact box_le (box_right _ _) (power hu) (P.pi_in j)

lemma mult_X_X [IsGalois ℚ K] (h : j < k) :
    mult (P.X j) (P.X k) = P.q ^ (Module.finrank ℚ K * P.e k) := by
  rw [mult, P.box_lo h, ← mult, (P.X_U j).mult_pow, P.mult_X_U, pow_mul]

end OAI.NumberTheory.RankCircuits.WPrism
