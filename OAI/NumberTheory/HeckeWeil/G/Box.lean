/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Power

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

open Web

variable {F : Frame} {A B C : F} {W : Web F}

section
variable [CompleteCat W]

lemma ten_chord_l (x : W A) (y y' : W B) (t : I) :
    x ⊗ᵍ chord y y' t = chord (x ⊗ᵍ y) (x ⊗ᵍ y') t :=
  (isometry_ten_l x).map_chord y y' t

lemma ten_chord_r (x x' : W A) (y : W B) (t : I) :
    chord x x' t ⊗ᵍ y = chord (x ⊗ᵍ y) (x' ⊗ᵍ y) t :=
  (isometry_ten_r y).map_chord x x' t

private lemma dist_ten_chord_left (x x' : W A) (y y' : W B) (t : I) :
    dist (chord x x' t ⊗ᵍ chord y y' t) (x ⊗ᵍ y) ≤ t * dist (x ⊗ᵍ y) (x' ⊗ᵍ y') := by
  have h₀ := cn (x ⊗ᵍ y) (x ⊗ᵍ y') t (x ⊗ᵍ y)
  have h₁ := cn (x' ⊗ᵍ y) (x' ⊗ᵍ y') t (x ⊗ᵍ y)
  have h₂ := cn (x ⊗ᵍ chord y y' t) (x' ⊗ᵍ chord y y' t) t (x ⊗ᵍ y)
  rw [← ten_chord_l] at h₀ h₁
  rw [← ten_chord_r] at h₂
  simp only [dist_self, dist_ten_l, dist_ten_r] at h₀ h₁ h₂
  rw [dist_comm]
  have ht := unitInterval.nonneg t
  have hu := unitInterval.one_minus_nonneg t
  apply le_of_sq_le_sq _ (by positivity)
  linear_combination (1 - (t : ℝ)) * h₀ + (t : ℝ) * h₁ + h₂

/-- Simultaneous interpolation follows automatically from
separate isometry. -/
lemma ten_chord (x x' : W A) (y y' : W B) (t : I) :
    chord x x' t ⊗ᵍ chord y y' t = chord (x ⊗ᵍ y) (x' ⊗ᵍ y') t := by
  refine eq_chord (dist_ten_chord_left ..) ?_
  simpa only [chord_symm, unitInterval.coe_symm_eq, dist_comm (x' ⊗ᵍ y')] using
    dist_ten_chord_left x' x y' y (unitInterval.symm t)

/-- The parallelogram law for a box. -/
lemma box (x x' : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 + dist (x ⊗ᵍ y') (x' ⊗ᵍ y) ^ 2 =
      2 * dist x x' ^ 2 + 2 * dist y y' ^ 2 := by
  apply le_antisymm
  · have h := cross_le (x ⊗ᵍ y) (x ⊗ᵍ y') (x' ⊗ᵍ y) (x' ⊗ᵍ y')
    simp only [cross, dist_ten_l, dist_ten_r] at h
    linarith
  · let m := halfChord x x'
    have h₀ := cn (x ⊗ᵍ y') (x' ⊗ᵍ y') halfTime (x ⊗ᵍ y)
    have h₁ := cn (x ⊗ᵍ y') (x' ⊗ᵍ y') halfTime (x' ⊗ᵍ y)
    have h₂ := cn (x ⊗ᵍ y) (x' ⊗ᵍ y) halfTime (m ⊗ᵍ y')
    rw [← ten_chord_r] at h₀ h₁ h₂
    change dist (x ⊗ᵍ y) (m ⊗ᵍ y') ^ 2 ≤ _ at h₀
    change dist (x' ⊗ᵍ y) (m ⊗ᵍ y') ^ 2 ≤ _ at h₁
    change dist (m ⊗ᵍ y') (m ⊗ᵍ y) ^ 2 ≤ _ at h₂
    simp only [dist_ten_l, dist_ten_r, coe_halfTime] at h₀ h₁ h₂
    rw [dist_comm (x' ⊗ᵍ y) (x ⊗ᵍ y')] at h₁
    rw [dist_comm y', dist_comm (m ⊗ᵍ y'), dist_comm (m ⊗ᵍ y')] at h₂
    linarith

end

/-- The cross-term in a box. -/
def coupling (x x' : W A) (y y' : W B) : ℝ :=
  dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 - dist x x' ^ 2 - dist y y' ^ 2

lemma coupling_comm (x x' : W A) (y y' : W B) :
    coupling x x' y y' = coupling y y' x x' := by
  rw [coupling, coupling, dist_ten_comm]
  ring

lemma dist_sq_ten (x x' : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 + coupling x x' y y' := by
  rw [coupling]; ring

lemma coupling_le (x x' : W A) (y y' : W B) :
    coupling x x' y y' ≤ 2 * dist x x' * dist y y' := by
  rw [coupling]
  linear_combination pow_le_pow_left₀ dist_nonneg (dist_ten_le x x' y y') 2

variable [CompleteCat W]

lemma abs_coupling_le (x x' : W A) (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * dist x x' * dist y y' := by
  refine abs_le.mpr ⟨?_, coupling_le ..⟩
  have h := coupling_le x x' y' y
  rw [coupling, dist_comm y'] at h
  rw [coupling]
  linarith [box x x' y y']

/-- Cube calculation: apply parallelogram three ways. -/
lemma coupling_ten_left (x x' : W A) (y y' : W B) (z z' : W C) :
    coupling (x ⊗ᵍ y) (x' ⊗ᵍ y') z z' =
      coupling x x' z z' + coupling y y' z z' := by
  have h₀ := box x x' (y ⊗ᵍ z) (y' ⊗ᵍ z')
  have h₁ := box y y' (x ⊗ᵍ z) (x' ⊗ᵍ z')
  have h₂ := box (x ⊗ᵍ y') (x' ⊗ᵍ y) z z'
  let g := (F.assoc B A C)⁻¹ᵍ ≫ᵍ F.swap B A ⊠ᵍ F.id C
  rw [← W.dist_act g, ← W.dist_act g (y ⊗ᵍ x' ⊗ᵍ z')] at h₁
  simp only [g, act_seq, inv_assoc_act, act_par, act_swap, act_id] at h₁
  rw [dist_comm ((x' ⊗ᵍ y) ⊗ᵍ z')] at h₁
  rw [← W.dist_act (F.assoc A B C)⁻¹ᵍ,
      ← W.dist_act (F.assoc A B C)⁻¹ᵍ (x ⊗ᵍ y' ⊗ᵍ z')] at h₀
  simp only [inv_assoc_act] at h₀
  unfold coupling
  linarith [box x x' y y']

lemma coupling_ten_right (x x' : W A) (y y' : W B) (z z' : W C) :
    coupling x x' (y ⊗ᵍ z) (y' ⊗ᵍ z') =
      coupling x x' y y' + coupling x x' z z' := by
  rw [coupling_comm, coupling_ten_left, coupling_comm y, coupling_comm z]

lemma coupling_pow (x x' : W A) (n : ℕ) (y y' : W B) :
    coupling (powPt x n) (powPt x' n) y y' = n * coupling x x' y y' := by
  induction n with
  | zero => simp [coupling]
  | succ n ih =>
    rw [powPt_succ, powPt_succ, coupling_ten_left, ih, Nat.cast_succ]
    ring

end OAI.NumberTheory.HeckeWeil.G
