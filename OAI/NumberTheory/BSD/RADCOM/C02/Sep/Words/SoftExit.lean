module

public import OAI.NumberTheory.HeckeWeil.AR.WBT

/-! Projection onto a moving order interval in a weak lattice.
Both sides of the interval are controlled by one chord. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.SoftExit
open scoped unitInterval
variable {X : Type*} [WBT X] {x y : X} {t η : ℝ}

lemma same (a : X) (u : I) : chord a a u = a := by
  apply dist_eq_zero.mp
  rw [dist_chord_left, dist_self, mul_zero]

/-- Project y onto the order interval of radius t about x. -/
def tube (x y : X) (t : ℝ) := y ⊓ shift x t ⊔ shift x (-t)

lemma bounds (ht : 0 ≤ t) : shift x (-t) ≤ tube x y t ∧ tube x y t ≤ shift x t :=
  ⟨le_sup_right, sup_le inf_le_right (monotone_shift _ (by linarith))⟩

lemma between (ht : 0 ≤ t) : x ⊓ y ≤ tube x y t ∧ tube x y t ≤ x ⊔ y :=
  ⟨le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans (le_shift _ ht))),
    sup_le (inf_le_left.trans le_sup_right) ((shift_le _ (by linarith)).trans le_sup_left)⟩

/-- The two projections control complementary parts of the squared distance. -/
lemma gain (ht : 0 ≤ t) :
    dist x (tube x y t) ^ 2 + dist x (tube y x t) ^ 2 ≤ dist x y ^ 2 := by
  have a := (projects_inf y (shift x t)).sq_le (le_shift x ht)
  have b := (projects_sup (y ⊓ shift x t) (shift x (-t))).sq_le (shift_le x (neg_nonpos.mpr ht))
  have p := dist_sq_rectangle x (tube y x t)
  have low : x ⊓ tube y x t = x ⊓ shift y t :=
    le_antisymm (inf_le_inf le_rfl (bounds ht).2) (le_inf inf_le_left le_sup_left)
  have high : x ⊔ tube y x t = x ⊔ shift y (-t) :=
    le_antisymm (sup_le le_sup_left (sup_le (inf_le_left.trans le_sup_left) le_sup_right))
      (sup_le_sup le_rfl le_sup_right)
  -- Shift the two sides of the rectangle back to the cuts used in a and b.
  rw [low, high, dist_inf_eq_sup, ← dist_inf_eq_sup', ← dist_shift (shift y t) _ (-t),
    ← dist_shift (x ⊓ shift y (-t)) _ t, shift_sup, shift_inf, shift_shift, shift_shift,
    add_neg_cancel, neg_add_cancel, shift_zero, sup_comm _ y,
    inf_comm (shift x t), dist_comm (y ⊓ _) y] at p
  rw [← dist_inf_eq_sup', inf_assoc, inf_eq_right.mpr (monotone_shift x (by linarith : -t ≤ t)),
    dist_inf_eq_sup'] at b
  rw [dist_comm, dist_comm x y]
  unfold tube at *
  linarith only [a, b, p]

/-- A common chord gives an order interval containing both projections.
Its length is an upper bound for their distance by the rectangle law. -/
lemma move {z : X} (h : shift x (-η) ≤ z) (k : z ≤ shift x η)
    (e : 0 ≤ η) (ht : η < t) :
    dist (tube x y t) (tube z y t) ≤ 2 * η / (t + η) * dist x y := by
  have p : 0 < t + η := by linarith
  let a := tube x y (t + η)
  let u : I := ⟨2 * η / (t + η), by positivity, (div_le_one p).mpr (by linarith)⟩
  let b := chord a x u
  have hu : (u : ℝ) * (t + η) = 2 * η := div_mul_cancel₀ _ p.ne'
  have lo := chord_mono (bounds (x := x) (y := y) p.le).1 (shift_zero x).le u
  have hi := chord_mono (bounds (x := x) (y := y) p.le).2 (shift_zero x).ge u
  rw [chord_shift, same, show (1 - (u : ℝ)) * -(t + η) + u * 0 = η + -t by linarith] at lo
  rw [chord_shift, same, show (1 - (u : ℝ)) * (t + η) + u * 0 = -η + t by linarith] at hi
  -- Every intermediate window contains b and lies inside the wider
  -- window used for a. Modularity puts its projection between a ⊓ b and a ⊔ b.
  have box (v : X) (l : shift x (-η) ≤ v) (r : v ≤ shift x η) :
      a ⊓ b ≤ tube v y t ∧ tube v y t ≤ a ⊔ b := by
    have low := shift_mono (-t) l
    have high := shift_mono t r
    simp only [shift_shift, show -η + -t = -(t + η) by ring, add_comm η t] at low high
    have bl : shift v (-t) ≤ b :=
      (shift_mono (-t) r).trans (by simpa only [shift_shift] using lo)
    have bh : b ≤ shift v t := hi.trans (by simpa only [shift_shift] using shift_mono t l)
    refine ⟨?_, sup_le_sup ((inf_le_inf le_rfl high).trans le_sup_left) bl⟩
    rw [tube, sup_comm, ← sup_inf_assoc_of_le _ (show shift v (-t) ≤ shift v t from bl.trans bh)]
    exact inf_le_inf (sup_le (inf_le_left.trans le_sup_right) (low.trans le_sup_left)) bh
  obtain ⟨l, r⟩ := box x (shift_le _ (by linarith)) (le_shift _ e)
  obtain ⟨m, n⟩ := box z h k
  rw [← dist_inf_sup]
  refine (dist_mono_right (le_inf l m) inf_le_sup).trans
    ((dist_mono_left (l.trans le_sup_left) (sup_le r n)).trans ?_)
  rw [dist_inf_sup, dist_comm]
  unfold b
  rw [dist_chord_left, dist_comm a x]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (gain p.le)) dist_nonneg) u.prop.1

end OAI.NumberTheory.HeckeWeil.AR.SoftExit
