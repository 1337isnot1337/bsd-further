/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Core

/-!
## Balancing two additive masses

If a subadditive surplus is positive somewhere and bounded by both masses,
we can find an interval with positive surplus on which the two normalized
masses are arbitrarily close. Maximize the surplus divided by the geometric
mean. Supporting linear bounds at nearby ratios control every subinterval.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open Real
variable {L : Type*} [Lattice L]

def AddMass (m : Seg L → ℝ) : Prop :=
  ∀ (I : Seg L) {x} (h : x ∈ I), m (I.left h) + m (I.right h) = m I

lemma balance_pair {m n F : Seg L → ℝ}
    (mp : ∀ I, 0 ≤ m I) (np : ∀ I, 0 ≤ n I) (ma : AddMass m) (na : AddMass n)
    (sub : ∀ (I : Seg L) {x} (h : x ∈ I), F I ≤ F (I.left h) + F (I.right h))
    (fm : ∀ I, F I ≤ m I) (fn : ∀ I, F I ≤ n I) (pos : ∃ I, 0 < F I)
    {e : ℝ} (he : 0 < e) (small : e ≤ 1) :
    ∃ I, 0 < F I ∧ ∃ b, 0 < b ∧ b * m I = n I ∧
      ∀ J ≤ I, b * m J ≤ n J + 2 * e * n I := by
  let s := (fun I => F I / (√(m I) * √(n I))) '' {I | 0 < F I}
  let c := sSup s
  have amgm (I) (u v : ℝ) :
      2 * u * v * (√(m I) * √(n I)) ≤ u^2 * m I + v^2 * n I := by
    linear_combination sq_nonneg (u * √(m I) - v * √(n I)) +
      u^2 * Real.sq_sqrt (mp I) + v^2 * Real.sq_sqrt (np I)
  have bd : BddAbove s := by
    refine ⟨1, ?_⟩
    rintro _ ⟨I, h, rfl⟩
    change 0 < F I at h
    have := h.trans_le (fm I)
    have := h.trans_le (fn I)
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_trans (le_of_eq (Real.mul_self_sqrt h.le).symm)
      (mul_le_mul (sqrt_le_sqrt (fm I)) (sqrt_le_sqrt (fn I)) (by positivity) (by positivity))
  have cp : 0 < c := by
    obtain ⟨I,h⟩ := pos
    have := h.trans_le (fm I)
    have := h.trans_le (fn I)
    exact lt_of_lt_of_le (by positivity) (le_csSup bd ⟨I,h,rfl⟩)
  have bound (J) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      2*u*v*F J ≤ c * (u^2*m J + v^2*n J) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (amgm J u v) cp.le)
    rw [mul_left_comm c]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : 0 < F J
    · have := h.trans_le (fm J)
      have := h.trans_le (fn J)
      exact (div_le_iff₀ (by positivity)).mp (le_csSup bd ⟨J,h,rfl⟩)
    exact le_trans (le_of_not_gt h) (by positivity)
  have ne : s.Nonempty := Set.Nonempty.image _ pos
  obtain ⟨_,⟨I,hI,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne
    (show c - c * e^2 / 4 < c from sub_lt_self _ (by positivity))
  change 0 < F I at hI
  have mi := hI.trans_le (fm I)
  have ni := hI.trans_le (fn I)
  let t := √(n I) / √(m I)
  have ht : 0 < t := by unfold t; positivity
  have eq : t * (√(m I) * √(n I)) = n I := by
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_self_sqrt ni.le]
  have tm : t^2 * m I = n I := by
    rw [div_pow, sq_sqrt mi.le, sq_sqrt ni.le, div_mul_cancel₀ _ mi.ne']
  -- Freeze the supporting line at I. Its slack is a budget,
  -- so the near equality on I propagates to every J inside it.
  let gap J := c * (t^2*m J + 1^2*n J) - 2*t*1*F J
  have g : Budget gap := by
    refine ⟨fun J => sub_nonneg.mpr (bound J t 1 ht one_pos), ?_⟩
    intro J x h
    unfold gap
    linear_combination 2*t * sub J h + c*t^2 * ma J h + c * na J h
  have cost : gap I ≤ c * e^2 * n I / 2 := by
    unfold gap
    rw [tm]
    replace near := (lt_div_iff₀ (by positivity)).mp near
    linear_combination 2*t * near + (2*c - c*e^2/2) * eq.symm
  refine ⟨I,hI,t^2,by positivity,tm,fun J h => ?_⟩
  have mono : n J ≤ n I := (show Budget n from ⟨np,fun K _ h => (na K h).le⟩).mono h
  have slack := (g.mono h).trans cost
  unfold gap at slack
  -- Tilt the line by e. Its first variation measures the mass imbalance.
  apply le_of_mul_le_mul_left _ (mul_pos cp he)
  linear_combination (1+e) * slack + bound J t (1+e) ht (by positivity) +
    c*e^2 * mono + c*e^2*n I/2 * small

end OAI.NumberTheory.ShaFiniteness.Thermal
