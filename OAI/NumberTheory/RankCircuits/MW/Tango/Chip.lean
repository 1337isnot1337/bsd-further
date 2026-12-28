/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.RankCircuits.Tally.Tactic
public import OAI.NumberTheory.RankCircuits.Tally.Finset
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}

/-- Directions:
 * a old marked gradient (prefix K)
 * b new column gradient
 * g new marked gradient = a+b
 * c mixed gradient
-/
inductive Axis (K : Finset ι) where
  | a
  | b
  | g
  | c (i : K)
  deriving DecidableEq

open Axis

def axisEquiv : Option (Option (Option K)) ≃ Axis K where
  toFun
    | none => a
    | some none => b
    | some (some none) => g
    | some (some (some i)) => c i
  invFun
    | a => none
    | b => some none
    | g => some (some none)
    | c i => some (some (some i))
  left_inv := by rintro (_|(_|(_|_))) <;> rfl
  right_inv := by rintro (_|_|_|_) <;> rfl

instance : Fintype (Axis K) := Fintype.ofEquiv _ axisEquiv

lemma sum_axis (f : Axis K → ℝ) :
    (∑ v, f v) = f a + (f b + (f g + ∑ i, f (c i))) := by
  rw [← axisEquiv.sum_comp f,
    Fintype.sum_option, Fintype.sum_option, Fintype.sum_option]
  rfl

/-- One chipped probe (one extra besides a ± pair on each axis). -/
abbrev Chip (K : Finset ι) := Option (Axis K × Bool)

lemma sum_chip (f : Chip K → ℝ) :
    (∑ i, f i) = f none + ∑ v, (f (some (v,true)) + f (some (v,false))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

def sign : Bool → ℝ
  | true => 1
  | false => -1

def dir : Chip K → Axis K
  | none => b
  | some (v,_) => v

def side : Chip K → Bool
  | none => true
  | some (_,s) => s

def β (δ : ℝ) : Chip K → ℝ
  | none => 4*δ
  | some (a,_) => 1
  | some (b,_) => 1
  | some (g,_) => δ
  | some (c _,_) => 1

def mass (z : ι → ℝ) := ∑ i, z i ^ 2
def unit (n : ι) : ι → ℝ := Pi.single n 1

lemma mass_zero : mass (0 : ι → ℝ) = 0 := by simp [mass]

lemma mass_nonneg (z : ι → ℝ) : 0 ≤ mass z :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_neg (z : ι → ℝ) : mass (-z) = mass z := by simp [mass]

lemma mass_comm (x y : ι → ℝ) : mass (x-y) = mass (y-x) := by
  rw [← mass_neg, neg_sub]

lemma mass_sub_le (x y : ι → ℝ) :
    mass (x-y) ≤ 2*(mass x + mass y) := by
  unfold mass
  focus_sum
  intro i
  rw [Pi.sub_apply]
  cash [x i + y i]

lemma mass_single_add (z : ι → ℝ) (n : ι) (r : ℝ) :
    mass (Pi.single n r + z) = mass z + (r^2 + 2*r*z n) := by
  simp only [mass, Pi.add_apply, add_sq, sum_add_distrib]
  simp [Pi.single_apply, ite_pow, mul_ite, ite_mul]
  cash only

lemma mass_single (n : ι) (r : ℝ) : mass (Pi.single n r : ι → ℝ) = r^2 := by
  simpa [mass_zero] using mass_single_add (0 : ι → ℝ) n r

lemma mass_unit (n : ι) : mass (unit n) = 1 := by
  rw [unit, mass_single, one_pow]

lemma mass_single_sub (z : ι → ℝ) (n : ι) (r : ℝ) :
    mass (Pi.single n r - z) = mass z + (r^2 - 2*r*z n) := by
  rw [sub_eq_add_neg, mass_single_add, Pi.neg_apply, mass_neg, mul_neg]; rfl

def locus (n : ι) (δ : ℝ) : Chip K → (ι → ℝ)
  | none => Pi.single n 1
  | some (a,s) => Pi.single n (1 + sign s * δ)
  | some (b,s) => Pi.single n (1 - sign s * δ)
  | some (g,s) => Pi.single n (-sign s)
  | some (c i,s) => Pi.single i.val (-sign s * δ) + Pi.single n 1

lemma locus_in {n : ι} {δ : ℝ} (R : Subring ℝ) (hδ : δ ∈ R)
    (p : Chip K) (j : ι) : locus n δ p j ∈ R := by
  have single (i : ι) (r : ℝ) (h : r ∈ R) : (Pi.single i r : ι → ℝ) j ∈ R := by
    rw [Pi.single_apply]; split; exact h; exact R.zero_mem
  rcases p with (_|⟨v,s⟩)
  · exact single _ 1 R.one_mem
  have hs : sign s ∈ R := by
    cases s
    · exact R.neg_mem R.one_mem
    exact R.one_mem
  cases v
  · exact single _ _ (R.add_mem R.one_mem (R.mul_mem hs hδ))
  · exact single _ _ (R.sub_mem R.one_mem (R.mul_mem hs hδ))
  · exact single _ _ (R.neg_mem hs)
  · rw [locus, Pi.add_apply]
    exact R.add_mem (single _ _ (R.mul_mem (R.neg_mem hs) hδ)) (single _ _ R.one_mem)

variable {n : ι} {δ : ℝ}

lemma ki_ne (hn : n ∉ K) (i : K) : i.val ≠ n := fun h => hn (h ▸ i.property)

lemma β_nn (hδ : 0 ≤ δ) (p : Chip K) : 0 ≤ β δ p := by
  rcases p with (_|⟨v,s⟩)
  · rw [β]; cash
  cases v <;> rw [β] <;> cash

lemma β_sum : (∑ p : Chip K, β δ p) = 4 + 2*K.card + 6*δ := by
  rw [sum_chip, sum_axis]
  simp only [β, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  cash

lemma mass_locus (hn : n ∉ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (p : Chip K) :
    1/2 ≤ mass (locus n δ p) ∧ mass (locus n δ p) ≤ 2 := by
  rcases p with (_|⟨v,s⟩)
  · rw [locus, mass_single]; constructor <;> cash
  have : sign s = 1 ∨ sign s = -1 := by cases s; exact .inr rfl; exact .inl rfl
  cases v
  case c i =>
    rw [locus, mass_single_add, mass_single, Pi.single_eq_of_ne (ki_ne hn i)]
    rcases this with h|h <;> rw [h] <;> constructor <;> cash
  all_goals
    rw [locus, mass_single]
    rcases this with h|h <;> rw [h] <;> constructor <;> cash

/-- Constant moment supported on b. -/
lemma moment (f : Axis K → ℝ) :
    (∑ p : Chip K, β δ p * sign (side p) * f (dir p)) = 4*δ*f b := by
  rw [sum_chip, sum_axis]
  simp only [β, side, dir, sign]
  atom_sum
  cash

/-- Squared-distance moment. -/
lemma momentum (hn : n ∉ K) (f : Axis K → ℝ) (z : ι → ℝ) :
    (∑ p : Chip K, β δ p * mass (locus n δ p - z) * sign (side p) * f (dir p)) =
    4*δ*(f a + mass z * f b + z n * (f g - f a - f b) + ∑ i : K, z i * f (c i)) := by
  have mix (i : K) (r : ℝ) :
      mass (Pi.single i.val r + Pi.single n 1 - z) =
      mass (Pi.single n 1 - z) + (r^2 - 2*r*z i) := by
    rw [add_sub_assoc, mass_single_add, Pi.sub_apply, Pi.single_eq_of_ne (ki_ne hn i)]
    cash only
  rw [sum_chip, sum_axis]
  simp only [β, locus, sign, side, dir, mix, mass_single_sub]
  atom_sum
  cash (expand := 40) only

lemma momentum_zero (hn : n ∉ K) (f : Axis K → ℝ) :
    (∑ p : Chip K, β δ p * mass (locus n δ p) * sign (side p) * f (dir p)) =
    4*δ*f a := by
  simpa [mass_zero] using momentum (δ := δ) hn f 0


/-- Tangent scalar product table (including row speed). -/
def gram : Axis K → Axis K → ℝ
  | a,a => K.card * (K.card + 2)
  | b,b => 3
  | a,b | b,a => K.card
  | a,g | g,a => K.card * (K.card + 3)
  | b,g | g,b => K.card + 3
  | g,g => (K.card + 1) * (K.card + 3)
  | c i, c j => if i=j then 4 else 0
  | _,_ => 0

/-- Force: price variation when adding a mark z in the new column. -/
def force (z : ι → ℝ) : Axis K → ℝ
  | a => K.card * (K.card + 2 + mass z)
  | b => K.card + 3 * mass z
  | g => (K.card + 3) * (K.card + mass z)
  | c i => 4*z i

lemma force_eq (z : ι → ℝ) (v : Axis K) :
    force z v = gram v a + mass z * gram v b + ∑ i : K, z i * gram v (c i) := by
  cases v
  case c i =>
    simp [gram, force, mul_ite, mul_comm]
  all_goals
    simp only [gram, mul_zero, sum_const_zero, force]
    cash

lemma gram_g (v : Axis K) : gram v g = gram v a + gram v b := by
  cases v <;> simp only [gram] <;> cash

/-- Signed force does no work in total on the chips. -/
lemma sum_force (hn : n ∉ K) :
    (∑ p : Chip K, β δ p * sign (side p) * force (locus n δ p) (dir p)) = 0 := by
  have hn' (i : K) (r : ℝ) : (Pi.single n r : ι → ℝ) i = 0 :=
    by rw [Pi.single_eq_of_ne (ki_ne hn i)]
  rw [sum_chip, sum_axis]
  simp only [β, side, dir, locus, sign, force, mass_single, Pi.add_apply, hn',
    Pi.single_eq_same, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  cash only

lemma sum_pair (hn : n ∉ K) :
    (∑ p : Chip K, ∑ q : Chip K,
      β δ p * β δ q * mass (locus n δ p - locus n δ q) *
        sign (side p) * sign (side q) * gram (dir p) (dir q)) = 0 := by
  calc
    _ = 4*δ * ∑ p : Chip K, β δ p * sign (side p) * force (locus n δ p) (dir p) := by
      focus_sum
      intro p
      calc
        _ = β δ p * sign (side p) * ∑ q : Chip K, β δ q *
            mass (locus n δ q - locus n δ p) * sign (side q) * gram (dir p) (dir q) := by
          focus_sum
          intro q
          rw [mass_comm]
          cash
        _ = _ := by rw [momentum hn, force_eq, gram_g]; cash
    _ = _ := by rw [sum_force hn, mul_zero]


lemma sum_dir (hn : n ∉ K) (hδ : 0 ≤ δ)
    (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (L : Axis K → Bool → ℝ) (hp : ∀ v, L v true + L v false ≤ 0) :
    (∑ p : Chip K, β δ p * (A * mass (locus n δ p) + B) * L (dir p) (side p)) ≤
    4*δ*(A * L a true + B * L b true) := by
  let f v := L v true
  calc
    _ ≤ A * (∑ p : Chip K, β δ p * mass (locus n δ p) * sign (side p) * f (dir p)) +
        B * (∑ p : Chip K, β δ p * sign (side p) * f (dir p)) := by
      focus_sum
      intro p
      have hh : L (dir p) (side p) ≤ sign (side p) * f (dir p) := by
        unfold f
        cases side p <;> rw [sign] <;> cash only [hp (dir p)]
      cash [β_nn hδ p, mass_nonneg (locus n δ p)]
    _ = _ := by rw [momentum_zero hn, moment]; cash

/-- At the unit mark the extra probe and the negative g probe contribute zero.
The positive g probe has squared distance 4. Each a, b and c probe has
squared distance δ². -/
lemma test_moment (L : Axis K → Bool → ℝ) :
    (∑ p : Chip K, β δ p * mass (locus n δ p - unit n) * L (dir p) (side p)) =
      4 * δ * L g true + δ^2 * (L a true + L a false + (L b true + L b false) +
        ∑ i : K, (L (c i) true + L (c i) false)) := by
  rw [sum_chip, sum_axis]
  simp only [β, locus, unit, side, dir, sign, add_sub_cancel_right,
    ← Pi.single_sub, mass_single, neg_mul, one_mul, neg_neg, neg_sq]
  atom_sum
  cash only

lemma sum_test (hδ : 0 ≤ δ)
    {D : ℝ} (hD : 0 ≤ D)
    (L : Axis K → Bool → ℝ) (hL : ∀ v s, -D ≤ L v s) :
    4*δ * L g true - (∑ p : Chip K, β δ p) * δ^2 * D ≤
    ∑ p : Chip K, β δ p * mass (locus n δ p - unit n) * L (dir p) (side p) := by
  rw [test_moment, β_sum]
  have mixed : -(2 * K.card * D) ≤ ∑ i : K, (L (c i) true + L (c i) false) := by
    calc
      _ = ∑ _ : K, (-D + -D) := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        cash only
      _ ≤ _ := sum_le_sum fun i _ => add_le_add (hL (c i) true) (hL (c i) false)
  have pairs := add_le_add (add_le_add (hL a true) (hL a false))
    (add_le_add (hL b true) (hL b false))
  have lower := mul_le_mul_of_nonneg_left (add_le_add pairs mixed) (sq_nonneg δ)
  cash only [lower, mul_nonneg (pow_nonneg hδ 3) hD]

end OAI.NumberTheory.RankCircuits.MW.Tango
