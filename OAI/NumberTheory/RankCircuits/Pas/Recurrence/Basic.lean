/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Pas
open Real

variable {X : Type*} [MetricSpace X]

/-- Moving rays with quadratic Frobenius recurrence. -/
structure Roll (o : X) (M : ℤ → ℝ → X → X) (θ C : ℝ) : Prop where
  /-- RMT only needs j≥0 (fills dummy M's arbitrarily at j<0). -/
  recu : ∀ j, 0 ≤ j → ∀ x, M j x o = M (j + 1) (2 * cos θ * x) (M (j + 2) (-x) o)
  iso : ∀ j x, Isometry (M j x)
  add : ∀ j x y, M j x (M j y o) = M j (x + y) o
  speed : ∀ j x, dist (M j x o) o ≤ C * |x|
  comm0 : ∀ j x y, Function.Commute (M 0 y) (M j x)
  comm1 : ∀ j x y, Function.Commute (M 1 y) (M j x)

namespace Roll
variable {o : X} {M : ℤ → ℝ → X → X} {θ C : ℝ}
variable (h : Roll o M θ C)

include h

lemma zero (j : ℤ) : M j 0 o = o :=
  (h.iso j 0).injective (by rw [h.add, add_zero])

lemma C_nn : 0 ≤ C := by
  simpa using dist_nonneg.trans (h.speed 0 1)

omit h in
/-- Render in the e₀,e₁ (not orthonormal!) coordinates. -/
def beam (o : X) (M : ℤ → ℝ → X → X) (a b : ℝ) := M 0 a (M 1 b o)

lemma beam_zero (a : ℝ) : beam o M a 0 = M 0 a o := by
  rw [beam, h.zero]

lemma zero_beam (b : ℝ) : beam o M 0 b = M 1 b o := by
  rw [beam, h.comm0, h.zero]

lemma beam_add (a b c d : ℝ) :
    M 0 a (M 1 b (beam o M c d)) = beam o M (a+c) (b+d) := by
  rw [beam, h.comm1 0, h.add, h.comm0 1 _ c, h.comm0 1, h.add, beam, h.comm1 0]

lemma act_beam {j : ℤ} {x a b : ℝ} (he : M j x o = beam o M a b) (c d : ℝ) :
    M j x (beam o M c d) = beam o M (c+a) (d+b) := by
  rw [beam, ← h.comm0, ← h.comm1 j, he, h.beam_add]

lemma beam_speed0 (a b : ℝ) : dist (beam o M a b) o ≤ C * (|a| + |b|) := by
  rw [add_comm, mul_add]
  apply (dist_triangle _ (M 0 a o) _).trans
  rw [beam, (h.iso _ _).dist_eq]
  exact add_le_add (h.speed _ _) (h.speed _ _)

lemma beam_dist (a b c d : ℝ) :
    dist (beam o M a b) (beam o M c d) = dist (beam o M (a-c) (b-d)) o := by
  rw [← (h.iso 1 (-d)).dist_eq, ← (h.iso 0 (-c)).dist_eq, h.beam_add, h.beam_add]
  rw [neg_add_cancel, neg_add_cancel, h.beam_zero, h.zero]
  rw [add_comm _ a, add_comm _ b]
  rfl

lemma beam_speed (a b c d : ℝ) :
    dist (beam o M a b) (beam o M c d) ≤ C * (|a-c| + |b-d|) :=
  (h.beam_dist ..).trans_le (h.beam_speed0 ..)

/-- If the recurrence holds from `j` onward, a scalar solution that gives the correct
points at 0 and 1 also gives the point at `j`. Coordinates need not be unique. -/
lemma solve (a b : ℤ → ℝ)
    (h0 : ∀ x, M 0 x o = beam o M (a 0 * x) (b 0 * x))
    (h1 : ∀ x, M 1 x o = beam o M (a 1 * x) (b 1 * x))
    (ha : ∀ j, a j + a (j + 2) = 2 * cos θ * a (j + 1))
    (hb : ∀ j, b j + b (j + 2) = 2 * cos θ * b (j + 1))
    (j : ℤ) (hM : ∀ i ≥ j, ∀ x, M i x o = M (i + 1) (2 * cos θ * x) (M (i + 2) (-x) o)) :
    ∀ x, M j x o = beam o M (a j * x) (b j * x) := by
  let P (n : ℤ) := ∀ x, M n x o = beam o M (a n*x) (b n*x)
  have red {n} (hp : P (n+1)) (x : ℝ) :
      M (n+1) (2 * cos θ * x) (beam o M (a (n+2)*-x) (b (n+2)*-x)) =
      beam o M (a n*x) (b n*x) := by
    rw [h.act_beam (hp _)]
    congr 1
    · linear_combination -x * ha n
    · linear_combination -x * hb n
  suffices P j ∧ P (j+1) from this.1
  induction j using Int.induction_on with
  | zero => exact ⟨h0, h1⟩
  | succ n ih =>
    obtain ⟨hp, hp'⟩ := ih (fun i hi => h.recu i (by omega))
    refine ⟨hp', ?_⟩
    rw [add_assoc, one_add_one_eq_two]
    intro x
    obtain ⟨x, rfl⟩ : ∃ y, x = -y := ⟨-x, by simp⟩
    apply (h.iso (n+1) (2 * cos θ * x)).injective
    rw [red hp', ← h.recu n (by omega), hp]
  | pred n ih =>
    obtain ⟨hp, hp'⟩ := ih (fun i hi => hM i (by omega))
    rw [← sub_add_cancel (-(n : ℤ)) 1] at hp hp'
    rw [add_assoc, one_add_one_eq_two] at hp'
    refine ⟨fun x => ?_, hp⟩
    rw [hM _ le_rfl, hp', red hp]

/-- At a repeated root the two initial rays are collinear. -/
private lemma degenerate_ray (hθ : sin θ = 0) (t : ℝ) :
    M 1 t o = M 0 (cos θ * t) o := by
  have sqc : cos θ ^ 2 = 1 := by
    simpa [hθ] using sin_sq_add_cos_sq θ
  have hc : cos θ ≠ 0 := by
    intro he
    simp [he] at sqc
  have step (i : ℤ) : cos θ * cos θ ^ (i + 1) = cos θ ^ i := by
    rw [zpow_add₀ hc, zpow_one, mul_left_comm, ← sq, sqc, mul_one]
  -- The repeated root gives affine coefficients after removing the sign (cos θ)^j.
  have affine (j : ℤ) (hj : 0 ≤ j) (x : ℝ) :
      M j x o = beam o M ((1 - (j : ℝ)) * cos θ ^ j * x) (j * cos θ * cos θ ^ j * x) := by
    refine h.solve (fun i => (1 - (i : ℝ)) * cos θ ^ i) (fun i => i * cos θ * cos θ ^ i)
      (by simp [h.beam_zero]) (by simp [← sq, sqc, h.zero_beam]) ?_ ?_ j
      (fun i hi => h.recu i (hj.trans hi)) x
    all_goals
      intro i
      rw [zpow_add₀ hc i 2, zpow_ofNat, sqc, mul_assoc 2,
        mul_left_comm (cos θ) _ (cos θ ^ (i + 1)), step]
      push_cast
      ring
  -- For n > 0, set x = cos θ * t / (2n). The distance between the initial
  -- points equals that between rays 2n and 0 at x, which is at most 2C|x|.
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (cos θ * t / 2)).abs.const_mul C
  have bound := lim.add lim
  rw [abs_zero, mul_zero, add_zero] at bound
  apply ge_of_tendsto bound
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  let x := cos θ * t / 2 / n
  have hx : (2 * (n : ℝ)) * x = cos θ * t := by
    unfold x
    field_simp
  have e := affine (2 * n) (by positivity) x
  rw [zpow_mul, zpow_ofNat, sqc, one_zpow] at e
  push_cast at e
  have hd : dist (M 1 t o) (M 0 (cos θ * t) o) = dist (M (2 * n) x o) (M 0 x o) := by
    rw [e, ← h.zero_beam, ← h.beam_zero, ← h.beam_zero x, h.beam_dist, h.beam_dist]
    congr 2
    · linear_combination hx
    · linear_combination -cos θ * hx - t * sqc
  rw [hd]
  exact (dist_triangle_right _ _ o).trans (add_le_add (h.speed ..) (h.speed ..))

omit h in
def vb (θ t : ℝ) := sin t / sin θ
omit h in
def va (θ t : ℝ) := cos t - cos θ * vb θ t

private lemma formula (j : ℤ)
    (hM : ∀ i ≥ j, ∀ x, M i x o = M (i + 1) (2 * cos θ * x) (M (i + 2) (-x) o))
    (x : ℝ) : M j x o = beam o M (va θ (j * θ) * x) (vb θ (j * θ) * x) := by
  have add {f : ℝ → ℝ} (h : ∀ t, f (t-θ) + f (t+θ) = 2 * cos θ * f t) (j : ℤ) :
      f (j*θ) + f (↑(j+2) * θ) = 2 * cos θ * f (↑(j+1)*θ) := by
    rw [← h]
    push_cast
    ring_nf
  refine h.solve (fun i => va θ (i * θ)) (fun i => vb θ (i * θ))
    (by simp [va, vb, h.beam_zero]) ?_ (add ?_) (add ?_) j hM x
  · by_cases hθ : sin θ = 0
    · simp [va, vb, hθ, h.beam_zero, h.degenerate_ray hθ]
    · simp [va, vb, hθ, h.zero_beam]
  all_goals
    intro t
    simp [va, vb, sin_sub, sin_add, cos_sub, cos_add]
    ring

theorem formula_nn (j : ℤ) (hj : 0 ≤ j) (x : ℝ)
    : M j x o = beam o M (va θ (j * θ) * x) (vb θ (j * θ) * x) :=
  h.formula j (fun i hi => h.recu i (hj.trans hi)) x

theorem formula_all
    (hM : ∀ j x, M j x o = M (j + 1) (2 * cos θ * x) (M (j + 2) (-x) o)) (j : ℤ) (x : ℝ)
    : M j x o = beam o M (va θ (j * θ) * x) (vb θ (j * θ) * x) :=
  h.formula j (fun i _ => hM i) x

end Roll
end OAI.NumberTheory.RankCircuits.Pas
