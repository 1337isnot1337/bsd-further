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
  -- Optimize the squared ratio. Completing the square gives a supporting
  -- inequality at every positive slope without choosing square roots.
  let s := (fun I => F I ^ 2 / (m I * n I)) '' {I | 0 < F I}
  let c := sSup s
  have bd : BddAbove s := by
    refine ⟨1, ?_⟩
    rintro _ ⟨I, h, rfl⟩
    change 0 < F I at h
    simpa only [sq] using
      div_le_one_of_le₀ (mul_le_mul (fm I) (fn I) h.le (mp I)) (mul_nonneg (mp I) (np I))
  have cp : 0 < c := by
    obtain ⟨I, h⟩ := pos
    exact lt_of_lt_of_le (div_pos (sq_pos_of_pos h)
      (mul_pos (h.trans_le (fm I)) (h.trans_le (fn I)))) (le_csSup bd ⟨I, h, rfl⟩)
  have bound (J) (r : ℝ) (hr : 0 < r) : 2*r*F J ≤ c*m J + r^2*n J := by
    by_cases h : 0 < F J
    · have hn := h.trans_le (fn J)
      have p := (div_le_iff₀ (mul_pos (h.trans_le (fm J)) hn)).mp (le_csSup bd ⟨J, h, rfl⟩)
      apply le_of_mul_le_mul_right _ hn
      linear_combination p + sq_nonneg (F J - r*n J)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)).trans
      (add_nonneg (mul_nonneg cp.le (mp J)) (mul_nonneg (sq_nonneg r) (np J)))
  have ne : s.Nonempty := Set.Nonempty.image _ pos
  obtain ⟨_, ⟨I, hI, rfl⟩, near⟩ := exists_lt_of_lt_csSup ne
    (show c / (1 + e^2/2) < c from div_lt_self cp (by nlinarith))
  change 0 < F I at hI
  have mi := hI.trans_le (fm I)
  have ni := hI.trans_le (fn I)
  let t := F I / n I
  have ht : 0 < t := div_pos hI ni
  have tn : t*n I = F I := div_mul_cancel₀ _ ni.ne'
  -- Freeze the supporting line at I. Its slack is a budget and controls
  -- the deviations on every subsegment.
  let gap J := c*m J + t^2*n J - 2*t*F J
  have g : Budget gap := by
    refine ⟨fun J => sub_nonneg.mpr (bound J t ht), ?_⟩
    intro J x h
    unfold gap
    linear_combination 2*t * sub J h + c * ma J h + t^2 * na J h
  have cost : gap I ≤ t^2 * e^2 * n I / 2 := by
    replace near := (div_lt_div_iff₀ (by positivity) (mul_pos mi ni)).mp near
    unfold gap t
    field_simp
    linarith only [near]
  refine ⟨I, hI, n I / m I, div_pos ni mi, div_mul_cancel₀ _ mi.ne', fun J h => ?_⟩
  have scale : t^2 * (n I / m I) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ mi]
    linear_combination bound I t ht + 2*t * tn
  have mono : n J ≤ n I := (show Budget n from ⟨np,fun K _ h => (na K h).le⟩).mono h
  have slack := (g.mono h).trans cost
  unfold gap at slack
  -- Tilt the line by e to bound the mass imbalance.
  have := mp J
  apply le_of_mul_le_mul_left _ (show 0 < t^2 * e by positivity)
  linear_combination (1+e) * slack + bound J (t*(1+e)) (by positivity) +
    t^2*e^2 * mono + t^2*e^2*n I/2 * small + e*m J * scale

end OAI.NumberTheory.ShaFiniteness.Thermal
