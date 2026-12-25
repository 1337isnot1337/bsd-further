/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Iterate

lemma exp_step (y : ℝ) : 2*exp (-(y+1)) ≤ exp (-y) := by
  calc
    _ ≤ exp 1 * exp (-(y+1)) := by gcongr; linarith [add_one_le_exp (1:ℝ)]
    _ = _ := by rw [← exp_add]; congr 1; ring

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
  calc
    _ ≤ exp (-(5*y))*exp y := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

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

/-- Each soft update can spend at most `p * δ` to remove `δ` of deficit.
Reserve `C * p * g` for a clip if the update falls short. -/
lemma trim {x g δ : ℝ} (law : Soft R p C) (hC : 1 ≤ C) (hg : C ≤ g)
    (hp : 0 ≤ p) (hδ : 0 < δ) (r : Reach R x d) (hd : 0 ≤ d)
    (fee : exp (-g) * (2 + d) ≤ p * δ) :
    Reach R (x + p * d + C * p * g) (δ + 2 * exp (-g)) := by
  have hg0 : 0 ≤ g := by linarith
  have room (x d : ℝ) (hd : 0 ≤ d) : x ≤ x + p * d + C * p * g :=
    (le_add_of_nonneg_right (mul_nonneg hp hd)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨n, hn⟩ := Archimedean.arch d hδ
  induction n generalizing x d with
  | zero =>
    rw [zero_smul] at hn
    exact r.mono (room x d hd) (by linarith [exp_pos (-g)])
  | succ n ih =>
    rw [succ_nsmul] at hn
    rcases le_total d δ with small | large
    · exact r.mono (room x d hd) (by linarith [exp_pos (-g)])
    rcases r.split (δ + exp (-g)) law hC hg with update | clipped
    · have next : Reach R (x + p * δ) (d - δ) :=
        update.mono (add_le_add le_rfl fee) (by linarith)
      have cheaper : exp (-g) * (2 + (d - δ)) ≤ p * δ := by
        apply le_trans _ fee
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (sub_le_self _ hδ.le)) (exp_pos _).le
      -- The update leaves the budget x + p * d unchanged.
      have result := ih next (sub_nonneg.mpr large) cheaper (by linarith)
      exact result.mono (by linarith) le_rfl
    · exact clipped.mono (add_le_add (le_add_of_nonneg_right (mul_nonneg hp hd)) le_rfl)
        (by linarith)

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
  calc
    _ ≤ 3 * exp (-3 * G) := by linarith only [he]
    _ ≤ exp G * exp (-3 * G) := by
      gcongr
      linarith [add_one_le_exp G]
    _ = _ := by
      rw [← exp_add]
      congr 1
      ring

/-- One ascending hard step. Exponential plus polynomial potential. -/
lemma hardFactor (h : Large C y) :
    2*(C*(2*(y+1))^4) ≤ exp y ∧
    C*(2*(y+1))^4 ≤ 16*((y+1)^6-y^6) := by
  obtain ⟨ci,cy,ten,rate⟩ := h
  have y1 : 1 ≤ y := by linarith
  constructor
  · have hy : 2*(y+1) ≤ y^2 := by nlinarith
    calc
      _ ≤ y*(y*(y^2)^4) := by gcongr; linarith
      _ = y^10 := by ring
      _ ≤ y^20 := by gcongr; decide
      _ ≤ _ := rate
  · have cy' : C ≤ y+1 := by linarith
    have pow : y^5 ≤ (y+1)^5 := by gcongr; linarith
    linear_combination (2*(y+1))^4*cy' + 16*y*pow

def upCost (M X y : ℝ) := X - 2 * exp (-y) + 16 * y ^ 6 * M⁻¹

lemma upStep (h : Large C y) (hm : 1 ≤ M) (law : Hard R M C (fun _ => 0))
    (r : Reach R (upCost M X y) (exp (-2*y))) :
    Reach R (upCost M X (y+1)) (exp (-2*(y+1))) := by
  have hg : C ≤ 2*(y+1) := by linarith [h.cy,h.ten]
  rw [neg_mul]
  apply (r.hard law h.ci hg (exp_pos _).le).mono _ le_rfl
  obtain ⟨factor,dy⟩ := hardFactor h
  have ci := h.ci
  have he : exp (-(2*(y+1))) ≤ exp (-2*y) := exp_le_exp.mpr (by linarith)
  have hid : exp y*exp (-2*y) = exp (-y) := by rw [← exp_add]; congr 1; ring
  unfold upCost
  linear_combination exp (-2*y)*factor + M⁻¹*dy + C*(2*(y+1))^4*he + hid + exp_step y

lemma up (big : ∀ y ≥ G, Large C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2*G))) (g : ℝ) :
    Reach R (X + 2*exp (-G) + 16*g^6*M⁻¹) (exp (-g)) := by
  have hG := (big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have iterate (n : ℕ) :
      Reach R (upCost M (X+2*exp (-G)) (G+n)) (exp (-2*(G+n))) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero, upCost, add_sub_cancel_right]
      exact r.mono (le_add_of_nonneg_right (by positivity)) le_rfl
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact upStep (big _ (by simp)) hm law ih
  have hy : G + ⌈g/2-G⌉₊ ≤ g := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ g/2-G)]
  refine (iterate ⌈g/2-G⌉₊).mono ?_ (exp_le_exp.mpr (by linarith [Nat.le_ceil (g/2-G)]))
  unfold upCost
  exact add_le_add (sub_le_self _ (by positivity)) (by gcongr)
