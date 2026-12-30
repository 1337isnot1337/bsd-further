/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Iterate

/-- A factor bounded by `exp y` costs at most `y` in the exponent. -/
private lemma absorb {a b c y : ℝ} (ha : a ≤ exp y) (h : y + b ≤ c) :
    a * exp b ≤ exp c := by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact ha.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr h))

lemma exp_step (y : ℝ) : 2*exp (-(y+1)) ≤ exp (-y) := by
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  exact absorb two (by linarith)

variable {C p X K M y d G : ℝ} {R : Region}

/-- Single soft update fee, both during descent and while forcing a clip. -/
lemma softFee (h : Large C y) (hd : d ≤ C*(5*(y+1))) :
    exp (-(5*y))*(2+d) ≤ exp (-4*y) := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have y1 : 1 ≤ y := ci.trans cy
  have bd : 2+d ≤ exp y := by
    calc
      _ ≤ y^3 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr ten)]
      _ ≤ y^20 := by gcongr; decide
      _ ≤ _ := rate
  rw [mul_comm]
  exact absorb bd (by linarith)

lemma downStep (h : Large C y) (law : Soft R p C)
    (r : Reach R (X+p+2*exp (-(y+1))) (C*(5*(y+1)))) :
    Reach R (X+p+2*exp (-y)) (C*(5*y)) := by
  have hg : C ≤ 5*y := by linarith [h.cy,h.ten]
  apply (r.soft law h.ci hg).mono _ le_rfl
  have : exp (-4*y) ≤ exp (-y) := exp_le_exp.mpr (by linarith [h.ten])
  linarith only [softFee h le_rfl,this,exp_step y]

/-- Start from arbitrarily far up if necessary. Each softer step pays
exponentially little; upon arrival at G the deficit is controlled. -/
lemma down (big : ∀ y ≥ G, Large C y) (hp : exp (-G) ≤ p) (hx : 0 ≤ X) (hk : 1 ≤ K)
    (seed : Seed R X K) (law : Soft R p C) :
    Reach R (X+3*p) (C*(5*G)) := by
  let P (y : ℝ) := Reach R (X+p+2*exp (-y)) (C*(5*y))
  obtain ⟨ci,cy⟩ := big G le_rfl
  have desc (n : ℕ) : P (G+n) → P G := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact fun h => ih (downStep (big _ (by simp)) law h)
  obtain ⟨d,r⟩ := seed.precise hk hx ((exp_pos _).trans_le hp)
  obtain ⟨n,hn⟩ := exists_nat_gt d
  have atG : P G := by
    apply desc n
    exact r.mono (by bound) (by nlinarith only [ci,cy,hn])
  exact Reach.mono atG (by linarith) le_rfl

/-- Choose a reachable deficit bound in `[0, d]` within `δ` of the infimum
at budget `x + p * d`. If this bound exceeds `δ`, an update that removes
`δ` would beat the infimum. Reserve `C * p * g` for the resulting clip. -/
lemma trim {x g δ : ℝ} (law : Soft R p C) (hC : 1 ≤ C) (hg : C ≤ g)
    (hp : 0 ≤ p) (hδ : 0 < δ) (r : Reach R x d) (hd : 0 ≤ d)
    (fee : exp (-g) * (2 + d) ≤ p * δ) :
    Reach R (x + p * d + C * p * g) (δ + 2 * exp (-g)) := by
  let S := {b : ℝ | 0 ≤ b ∧ b ≤ d ∧ Reach R (x + p * (d - b)) b}
  have start : d ∈ S := ⟨hd, le_rfl, by simpa using r⟩
  have bounded : BddBelow S := ⟨0, fun _ h => h.1⟩
  obtain ⟨b, ⟨hb, bd, reach⟩, near⟩ :=
    exists_lt_of_csInf_lt (Set.nonempty_of_mem start) (lt_add_of_pos_right (sInf S) hδ)
  have room : x + p * (d - b) ≤ x + p * d :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ hb) hp)
  rcases le_total b δ with small | large
  · have hg0 := hC.trans hg
    exact reach.mono (room.trans (le_add_of_nonneg_right (by positivity)))
      (small.trans (le_add_of_nonneg_right (by positivity)))
  rcases reach.split (δ + exp (-g)) law hC hg with update | clipped
  · -- Removing δ frees p * δ in the budget, enough to pay the update fee.
    have better : b - δ ∈ S := by
      refine ⟨sub_nonneg.mpr large, (sub_le_self _ hδ.le).trans bd, update.mono ?_ (by linarith)⟩
      linear_combination fee + exp (-g) * bd
    have lower := csInf_le bounded better
    linarith only [lower, near]
  · exact clipped.mono (add_le_add room le_rfl) (by linarith)

lemma clip (big : ∀ y ≥ G, Large C y) (hp : exp (-G) ≤ p) (hx : 0 ≤ X) (hk : 1 ≤ K)
    (seed : Seed R X K) (law : Soft R p C) :
    Reach R (X + (4 + 10*C*G)*p) (exp (-2*G)) := by
  have h := big G le_rfl
  have hG := h.ten
  have hp0 : 0 < p := (exp_pos _).trans_le hp
  have hg : C ≤ 5 * G := by linarith [h.cy]
  have fee := softFee h (d := C * (5 * G)) (by linarith [h.ci])
  rw [show -4 * G = -G + -3 * G by ring, exp_add] at fee
  have r := down big hp hx hk seed law
  have cost := fee.trans (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  have hd : 0 ≤ C * (5 * G) := mul_nonneg (by linarith [h.ci]) (by linarith)
  refine (trim law h.ci hg hp0.le (exp_pos _) r hd cost).mono (by linarith) ?_
  have he : exp (-(5 * G)) ≤ exp (-3 * G) := exp_le_exp.mpr (by linarith)
  have three : 3 ≤ exp G := by linarith [add_one_le_exp G]
  calc
    _ ≤ 3 * exp (-3 * G) := by linarith only [he]
    _ ≤ exp (-2 * G) := absorb three (by linarith)

/-- At scale `y + 1` the two exponential errors cost at most `exp (-y)`.
Keep the quartic charge separate for the sum over all steps. -/
lemma upStep (h : Large C y)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2 * y))) :
    Reach R (X + exp (-y) + C * (2 * (y + 1)) ^ 4 * M⁻¹) (exp (-2 * (y + 1))) := by
  obtain ⟨ci, cy, ten, rate⟩ := h
  have y1 := ci.trans cy
  have hg : C ≤ 2 * (y + 1) := by linarith
  rw [neg_mul]
  apply (r.hard law ci hg (exp_pos _).le).mono _ le_rfl
  have factor : 2 * (C * (2 * (y + 1)) ^ 4) ≤ exp y := by
    calc
      _ ≤ y * (y * (y ^ 2) ^ 4) := by
        have : 2 * (y + 1) ≤ y ^ 2 := by nlinarith
        gcongr
        linarith
      _ = y ^ 10 := by ring
      _ ≤ y ^ 20 := pow_le_pow_right₀ y1 (by decide)
      _ ≤ _ := rate
  have he : exp (-(2 * (y + 1))) ≤ exp (-2 * y) := exp_le_exp.mpr (by linarith)
  have errors : 2 * (C * (2 * (y + 1)) ^ 4) * exp (-2 * y) ≤ exp (-y) :=
    absorb factor (by linarith)
  linear_combination errors + C * (2 * (y + 1)) ^ 4 * he

lemma up (big : ∀ y ≥ G, Large C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2*G))) (g : ℝ) :
    Reach R (X + 2*exp (-G) + 16*g^6*M⁻¹) (exp (-g)) := by
  have hG := (big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have ci := (big G le_rfl).ci
  have cg : C ≤ g := by linarith [(big G le_rfl).cy]
  -- Reserve the geometric tail and bound each quartic charge at scale g.
  have iterate (n : ℕ) (hn : G + n ≤ g) :
      Reach R (X + 2 * exp (-G) - 2 * exp (-(G + n)) + n * (C * (2 * g) ^ 4 * M⁻¹))
        (exp (-2 * (G + n))) := by
    induction n with
    | zero => simpa using r
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hn ⊢
      have step := upStep (big (G + n) (by simp)) law (ih (by linarith))
      have charge : C * (2 * (G + n + 1)) ^ 4 * M⁻¹ ≤ C * (2 * g) ^ 4 * M⁻¹ := by
        gcongr
      exact step.mono (by linarith only [charge, exp_step (G + n)]) le_rfl
  -- With g ≥ 2G, taking ⌊g / 2⌋ steps ends between g / 2 and g.
  have hn := Nat.floor_le (by linarith : 0 ≤ g / 2)
  have endScale : g ≤ 2 * (G + ⌊g / 2⌋₊) := by linarith [Nat.lt_floor_add_one (g / 2)]
  refine (iterate ⌊g / 2⌋₊ (by linarith)).mono ?_ (exp_le_exp.mpr (by linarith))
  refine add_le_add (sub_le_self _ (by positivity)) ?_
  calc
    _ ≤ g * (g * (2 * g) ^ 4 * M⁻¹) := by
      have steps : (⌊g / 2⌋₊ : ℝ) ≤ g := by linarith
      have hg0 := ci.trans cg
      gcongr
    _ = _ := by ring
