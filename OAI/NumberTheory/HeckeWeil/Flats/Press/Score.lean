/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Pack
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Discrepancy

/-! The uncentered quadratic score suffices to pick a mix. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

variable {D B : Type} {n h k l : ℕ}

/-- Load or width, from local pin widths. -/
def sample (w : Port D → ℕ) [Fintype D] : Option (Port D) → ℕ
  | none => ∑ p, w p
  | some p => w p

/-- The total and its nonnegative parts contribute at most twice the squared total. -/
lemma sample_energy {I : Type} [Fintype I] (x : Option I → ℕ)
    (hx : x none = ∑ i, x (some i)) :
    ∑ p, x p ^ 2 ≤ 2 * x none ^ 2 := by
  rw [Fintype.sum_option, two_mul, hx]
  exact add_le_add le_rfl (sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _)

variable [Fintype D]

/-- Score per pack. -/
def score (w : Vec k → Port D → ℕ) : ℕ :=
  ∑ p, ∑ u ∈ range (k + 1), ∑ r ∈ heads k u, (∑ i ∈ packet u r, sample (w i) p) ^ 2

/-- At each level the packets partition the pack. For each stream, merging all
packets can only increase the sum of squares. -/
lemma score_le (w : Vec k → Port D → ℕ) :
    score w ≤ (k + 1) * (2 * (∑ i, ∑ p, w i p) ^ 2) := by
  let totals (p : Option (Port D)) := ∑ i, sample (w i) p
  rw [score, sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (k + 1), ∑ p, totals p ^ 2 := by
      refine sum_le_sum fun u _ => sum_le_sum fun p _ => ?_
      refine (sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
      exact (congrArg (· ^ 2) (sum_packets u (fun i => sample (w i) p))).le
    _ ≤ _ := by
      rw [sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_left _ (sample_energy totals sum_comm)

lemma score_bound (w : Vec k → Port D → ℕ) (c : ℕ) (hw : ∀ i, (∑ p, w i p) ≤ c) :
    score w ≤ (k + 1) * (2 * (2 ^ k * c) ^ 2) := by
  refine (score_le w).trans ?_
  gcongr
  simpa using sum_le_sum (s := univ) (fun i _ => hw i)

namespace Mix

open Walsh

variable (m m' : Mix n h k l)

/-- Centering doesn't affect comparisons (zero mode penalty same). -/
lemma diff (f : Lane n l → ℝ) :
    m.dispersion f - m'.dispersion f = m.variance f - m'.variance f := by
  have pos : 0 < (Fintype.card (Lane n l) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ pos.ne'
  simp only [mul_sub, dispersion_eq, variance_eq, ← sum_sub_distrib]
  symm
  apply sum_erase
  simp [total, loss, ch_symm 0]

end Mix

namespace Fabric

variable (f : Fabric D B (Lane n l)) (m : Mix n h k l)

/-- Score per base. -/
def bank (b : B) : ℕ := ∑ y, score fun i => f.w (b, m.get (y, i))

/-- Load or width stream indexed by base and role. -/
def streams (s : B × Option (Port D)) (x : Lane n l) : ℝ := f.vol (s.1, x) s.2

lemma sample_eq (z p) : sample (f.w z) p = f.vol z p := by cases p <;> rfl

variable [Fintype B]

lemma sum_bank : ((∑ b, f.bank m b : ℕ) : ℝ) = ∑ a, m.dispersion (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [bank, score, sample_eq]; push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

lemma loss_pack : (f.pack m.get).loss = ∑ a, m.variance (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [loss, err, rate_pack, vol_pack, f.rate_eq, Nat.cast_sum]
  rfl

lemma stream_energy : ∑ a, ∑ x, f.streams a x ^ 2 ≤ 2 * f.energy := by
  rw [Fintype.sum_prod_type, energy, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [streams]
  exact_mod_cast sample_energy (fun p => f.vol (b, x) p) rfl

/--
Pick mixer minimizing total score within short deck; this minimizes summed variance, so
meets mixing target.
-/
theorem mixed_pack
    (he : n = h + k) (best : ∀ i, (∑ b, f.bank m b) ≤ ∑ b, f.bank (Mix.deck he l i) b)
    : (f.pack m.get).Mixed := by
  rw [Mixed, loss_pack, energy_pack]
  refine (m.best_variance he f.streams ?_).trans ?_
  · intro i
    rw [← sub_nonpos]
    simp only [← sum_sub_distrib, ← Mix.diff]
    rw [sum_sub_distrib, ← sum_bank, ← sum_bank, sub_nonpos]
    exact_mod_cast best i
  · linear_combination (4 * (k + 1 : ℝ)) * f.stream_energy

end OAI.NumberTheory.HeckeWeil.Flats.Press.Fabric
