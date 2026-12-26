/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncAve
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.NoncommRing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter
open scoped Topology

variable {A : Type*} [NormedRing A]

theorem via {x y z : A} {a b : ℝ} (h : ‖x - y‖ ≤ a) (h' : ‖y - z‖ ≤ b) : ‖x - z‖ ≤ a + b :=
  (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h h')

variable [StarRing A] [CStarRing A]

theorem norm_unit (u : unitary A) : ‖(u:A)‖ ≤ 1 := by
  cases subsingleton_or_nontrivial A
  · rw [Subsingleton.elim (u : A) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_coe_unitary u).le

theorem norm_id : ‖(1:A)‖ ≤ 1 := norm_unit 1

variable [NormedAlgebra ℝ A] [StarModule ℝ A] {g : ℕ → Bool}

set_option linter.unusedSectionVars false

namespace HasAvgOn
variable {f : ℕ → A} {x : A}

theorem left (a : A) (h : HasAvgOn g f x) : HasAvgOn g (fun i => a * f i) (a * x) :=
  h.map (ContinuousLinearMap.mul ℝ A a)

theorem right (h : HasAvgOn g f x) (a : A) : HasAvgOn g (fun i => f i * a) (x * a) :=
  h.map ((ContinuousLinearMap.mul ℝ A).flip a)

theorem map_star (h : HasAvgOn g f x) : HasAvgOn g (fun i => star (f i)) (star x) :=
  h.map (starL' ℝ).toContinuousLinearMap
end HasAvgOn

structure Near (g : ℕ → Bool) (x : ℕ → ℕ → A) (d : ℝ) : Prop where
  pos : ∀ {i}, g i → 0 < density g
  nonneg : 0 ≤ d
  small : d ≤ 1 / 512
  herm : ∀ {i j}, g i → g j → star (x i j) = x j i
  diag : ∀ {i}, g i → ‖x i i - 1‖ ≤ d
  defect : ∀ {i j k}, g i → g j → g k → ‖x i k - x i j * x j k‖ ≤ d

def gram (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A := avgOn g (fun p => x i p * x p j)

def halfError (a : A) : A := (1 / 2 : ℝ) • (a - 1)

theorem halfError_add (a : A) : halfError a + halfError a = a - 1 := by
  rw [halfError, ← add_smul]
  norm_num

/-- Subtract the diagonal errors symmetrically, using the original entries
in both correction terms. This keeps the kernel Hermitian on the good rows. -/
def step (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A :=
  let y := gram g x
  if g i ∧ g j then y i j - (halfError (y i i) * x i j + x i j * halfError (y j j)) else 1

variable [FiniteDimensional ℝ A]

namespace Near
variable {x : ℕ → ℕ → A} {d : ℝ} (h : Near g x d) {i j k : ℕ}
include h

local notation "y" => gram g x
local notation "b" i:arg => halfError (y i i)
local notation "z" => step g x

theorem norm (hi : g i) (hj : g j) : ‖x i j‖ ≤ 2 := by
  have hdev : ‖x i j * x j i - 1‖ ≤ d + d :=
    via (by rw [norm_sub_rev]; exact h.defect hi hj hi) (h.diag hi)
  have hh := norm_le_norm_sub_add (x i j * x j i) 1
  rw [← h.herm hi hj, CStarRing.norm_self_mul_star, h.herm hi hj] at hh
  nlinarith only [hdev, hh, h.small, (norm_id (A := A))]

theorem has_gram (hi : g i) (hj : g j) : HasAvgOn g (fun p => x i p * x p j) (y i j) :=
  HasAvgOn.of_bound (r := 2 * 2) (by norm_num) (h.pos hi)
    (fun _ hp => norm_mul_le_of_le (h.norm hi hp) (h.norm hp hj))

theorem gram_close (hi : g i) (hj : g j) : ‖y i j - x i j‖ ≤ d := by
  rw [norm_sub_rev]
  exact ((HasAvgOn.const _).sub (h.has_gram hi hj)).norm_le_on (HasAvgOn.const d) (h.pos hi)
    (fun _ hp => h.defect hi hp hj)

theorem gram_herm (hi : g i) (hj : g j) : star (y i j) = y j i := by
  refine HasAvgOn.uniq ((h.has_gram hi hj).map_star.congr ?_) (h.has_gram hj hi) (h.pos hi)
  intro p hp
  rw [star_mul, h.herm hi hp, h.herm hp hj]

theorem step_herm (hi : g i) (hj : g j) : star (z i j) = z j i := by
  simp only [step, ite_eq_left (And.intro hi hj), ite_eq_left (And.intro hj hi), halfError,
    star_sub, star_add, star_mul, star_one, star_smul, star_trivial, h.herm hi hj,
    h.gram_herm hi hi, h.gram_herm hi hj, h.gram_herm hj hj, add_comm]

theorem halfError_le (hi : g i) : ‖b i‖ ≤ d := by
  rw [halfError, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith only [via (h.gram_close hi hi) (h.diag hi)]

theorem movement (hi : g i) (hj : g j) : ‖z i j - x i j‖ ≤ 5 * d := by
  simp only [step, ite_eq_left (And.intro hi hj)]
  rw [sub_right_comm]
  have corr := (norm_add_le ..).trans (add_le_add
    (norm_mul_le_of_le (h.halfError_le hi) (h.norm hi hj))
    (norm_mul_le_of_le (h.norm hi hj) (h.halfError_le hj)))
  exact (norm_sub_le ..).trans ((add_le_add (h.gram_close hi hj) corr).trans_eq (by ring))

/-- The diagonal error after one step is a sum of products of two errors. -/
theorem step_diag (hi : g i) : ‖z i i - 1‖ ≤ 2 * d ^ 2 := by
  have e : z i i - 1 = b i * (1 - x i i) + (1 - x i i) * b i := by
    simp only [step, ite_eq_left (And.intro hi hi)]
    rw [sub_right_comm, ← halfError_add]
    noncomm_ring
  have diag : ‖1 - x i i‖ ≤ d := (norm_sub_rev ..).trans_le (h.diag hi)
  rw [e]
  refine (norm_add_le ..).trans ?_
  exact (add_le_add (norm_mul_le_of_le (h.halfError_le hi) diag)
    (norm_mul_le_of_le diag (h.halfError_le hi))).trans_eq (by ring)

/-- The Schur complement with the original entries as coefficients
is the mean of products of two cocycle defects. -/
theorem schur (hi : g i) (hj : g j) (hk : g k) :
    ‖y i k - y i j * x j k - x i j * y j k + x i j * y j j * x j k‖ ≤ d ^ 2 := by
  have ha : HasAvgOn g
      (fun p => (x i p - x i j * x j p) * (x p k - x p j * x j k))
      (y i k - y i j * x j k - x i j * y j k + x i j * y j j * x j k) := by
    refine ((((h.has_gram hi hk).sub ((h.has_gram hi hj).right (x j k))).sub
      ((h.has_gram hj hk).left (x i j))).add
      (((h.has_gram hj hj).left (x i j)).right (x j k))).congr ?_
    intro p _
    noncomm_ring
  rw [sq]
  exact ha.norm_le_on (HasAvgOn.const _) (h.pos hi) fun _ hp =>
    norm_mul_le_of_le (h.defect hi hj hp) (h.defect hp hj hk)

theorem step_defect (hi : g i) (hj : g j) (hk : g k) :
    ‖z i k - z i j * z j k‖ ≤ 28 * d ^ 2 := by
  let D := x i k - x i j * x j k
  -- The two corrections at the middle index add up to the full diagonal error.
  have e : z i k - z i j * z j k =
      (y i k - y i j * x j k - x i j * y j k + x i j * y j j * x j k)
        - (b i * D + D * b k) - (z i j - x i j) * (z j k - x j k) := by
    have mid : y j j = 1 + (b j + b j) := by rw [halfError_add, add_comm, sub_add_cancel]
    -- Separate the product of the two increments before expanding the step.
    trans (z i k - z i j * x j k - x i j * z j k + x i j * x j k)
      - (z i j - x i j) * (z j k - x j k)
    · noncomm_ring
    apply congrArg (· - (z i j - x i j) * (z j k - x j k))
    rw [mid]
    simp only [step, ite_eq_left (And.intro hi hk), ite_eq_left (And.intro hi hj),
      ite_eq_left (And.intro hj hk), D]
    noncomm_ring
  rw [e]
  have ends := (norm_add_le ..).trans (add_le_add
    (norm_mul_le_of_le (h.halfError_le hi) (h.defect hi hj hk))
    (norm_mul_le_of_le (h.defect hi hj hk) (h.halfError_le hk)))
  have moves := norm_mul_le_of_le (h.movement hi hj) (h.movement hj hk)
  refine (norm_sub_le ..).trans ?_
  exact (add_le_add ((norm_sub_le ..).trans (add_le_add (h.schur hi hj hk) ends))
    moves).trans_eq (by ring)

theorem next : Near g z (d / 2) := by
  have hd : 28 * d ^ 2 ≤ d / 2 := by nlinarith only [h.nonneg, h.small]
  exact ⟨h.pos, div_nonneg h.nonneg (by norm_num), (half_le_self h.nonneg).trans h.small,
    fun hi hj => h.step_herm hi hj,
    fun hi => (h.step_diag hi).trans (by nlinarith only [hd]),
    fun hi hj hk => (h.step_defect hi hj hk).trans hd⟩

end Near

def iter (g : ℕ → Bool) (x : ℕ → ℕ → A) : ℕ → ℕ → ℕ → A
  | 0 => x
  | n + 1 => step g (iter g x n)

def fixed (g : ℕ → Bool) (x : ℕ → ℕ → A) (i j : ℕ) : A := limUnder atTop fun n => iter g x n i j

variable {x : ℕ → ℕ → A} {i j k : ℕ}

theorem iter_out (h : ¬(g i ∧ g j)) (n : ℕ) : iter g x (n + 1) i j = 1 := by
  rw [iter, step]
  exact ite_eq_right h

theorem tendsto_iter_out (h : ¬(g i ∧ g j)) : Tendsto (fun n => iter g x n i j) atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp (by simp [iter_out h])

namespace Near
variable {d : ℝ} (h : Near g x d)
include h

theorem iter_near (n : ℕ) : Near g (iter g x n) (d * (1 / 2) ^ n) := by
  induction n with
  | zero => simpa [iter]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_one_div, iter]
    exact ih.next

theorem iter_bound (hx : ‖x i j‖ ≤ 2) (n : ℕ) : ‖iter g x n i j‖ ≤ 2 := by
  by_cases hij : g i ∧ g j
  · exact (h.iter_near _).norm hij.1 hij.2
  cases n with
  | zero => exact hx
  | succ n =>
    rw [iter_out hij]
    exact norm_id.trans (by norm_num)

theorem moves (hi : g i) (hj : g j) (n : ℕ)
    : dist (iter g x n i j) (iter g x (n + 1) i j) ≤ 5 * d * (1 / 2) ^ n := by
  rw [dist_comm, dist_eq_norm, iter, mul_assoc]
  exact (h.iter_near n).movement hi hj

theorem tendsto_iter (i j : ℕ) : Tendsto (fun n => iter g x n i j) atTop (𝓝 (fixed g x i j)) := by
  have hc : ∃ a, Tendsto (fun n => iter g x n i j) atTop (𝓝 a) := by
    by_cases hij : g i ∧ g j
    · let := FiniteDimensional.proper ℝ A
      exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num)
        (h.moves hij.1 hij.2))
    · exact ⟨1, tendsto_iter_out hij⟩
  exact tendsto_nhds_limUnder hc

theorem fixed_close (hi : g i) (hj : g j) : ‖fixed g x i j - x i j‖ ≤ 10 * d := by
  rw [norm_sub_rev, ← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) (h.moves hi hj)
    (h.tendsto_iter i j)).trans_eq (by ring)

theorem fixed_star (hi : g i) (hj : g j) : star (fixed g x i j) = fixed g x j i :=
  tendsto_nhds_unique ((h.tendsto_iter i j).star.congr (fun n => (h.iter_near n).herm hi hj))
    (h.tendsto_iter j i)

omit h in
private theorem tendsto_err : Tendsto (fun n : ℕ => d * (1 / 2) ^ n) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      d

theorem fixed_diag (hi : g i) : fixed g x i i = 1 := by
  have hd :=
    le_of_tendsto_of_tendsto' ((h.tendsto_iter i i).sub tendsto_const_nhds).norm tendsto_err
      (fun n => (h.iter_near n).diag hi)
  simpa [sub_eq_zero] using hd

theorem fixed_cocycle (hi : g i) (hj : g j) (hk : g k)
    : fixed g x i k = fixed g x i j * fixed g x j k := by
  have hd :=
    le_of_tendsto_of_tendsto'
      ((h.tendsto_iter i k).sub ((h.tendsto_iter i j).mul (h.tendsto_iter j k))).norm tendsto_err
      (fun n => (h.iter_near n).defect hi hj hk)
  simpa [sub_eq_zero] using hd

theorem fixed_unitary (i j : ℕ) : fixed g x i j ∈ unitary A := by
  by_cases hij : g i ∧ g j
  · obtain ⟨hi, hj⟩ := hij
    constructor <;> rw [h.fixed_star hi hj]
    · rw [← h.fixed_cocycle hj hi hj, h.fixed_diag hj]
    · rw [← h.fixed_cocycle hi hj hi, h.fixed_diag hi]
  · rw [fixed, (tendsto_iter_out hij).limUnder_eq]
    exact (unitary A).one_mem

end Near

/-! ### Equivariance -/

variable {g' : ℕ → Bool} {x' : ℕ → ℕ → A} {π : ℕ → ℕ}

theorem gram_eq
    (hp : π =ᶠ[atTop] id) (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j)) (i j : ℕ)
    : gram g' x' i j = gram g x (π i) (π j) := by
  have hd : density g' = density g := avg_congr (by filter_upwards [hp] with p hp; rw [hg, hp]; rfl)
  unfold gram avgOn
  rw [hd]
  congr 1
  exact avg_congr (by filter_upwards [hp] with p hp; rw [hg, hx, hx, hp]; rfl)

theorem iter_eq
    (hp : π =ᶠ[atTop] id) (hg : ∀ i, g' i = g (π i)) (hx : ∀ i j, x' i j = x (π i) (π j))
    (n i j : ℕ)
    : iter g' x' n i j = iter g x n (π i) (π j) := by
  induction n generalizing i j with
  | zero => exact hx i j
  | succ n ih =>
    rw [iter, iter]
    simp only [step, hg, gram_eq hp hg ih, ih]

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
