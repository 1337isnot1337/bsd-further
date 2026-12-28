module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Contact
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Center

/-! Turning order bounds into metric costs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost

variable {D : ℕ}

lemma short {X : Type*} [WBT X] {x y : X} {r : ℝ} (h : 0 ≤ r)
    (u : Axis.rate X = 1) (a : shift x (-r) ≤ y) (b : y ≤ shift x r) :
    dist x y ≤ 2 * r := by
  have l := le_inf (shift_le x (neg_nonpos.mpr h)) a
  have k := sup_le (le_shift x h) b
  rw [← dist_inf_sup]
  refine (dist_mono_right l inf_le_sup).trans ((dist_mono_left (l.trans inf_le_sup) k).trans ?_)
  rw [dist_shift_self, u, sqrt_one, abs_of_nonpos (by linarith : -r - r ≤ 0)]
  linarith

lemma sqrt_dim (w : Words D) : √w.m ≤ 2 * √(log D) := by
  have c : D = 2 ^ w.m := by simpa [ZMod.card] using Fintype.card_congr w.equiv
  have k := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at k
  apply (sqrt_le_iff).mpr
  rw [show (D : ℝ) = ↑((2 : ℕ) ^ w.m) by exact_mod_cast c, Nat.cast_pow, Nat.cast_ofNat, log_pow,
    mul_pow, sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
  exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) w.m]⟩

end OAI.NumberTheory.BSD.RADCOM.WordPanel
