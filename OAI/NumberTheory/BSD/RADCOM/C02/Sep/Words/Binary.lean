module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Equiv.Fintype

/-! Binary decomposition works for an arbitrary number of bits.
Two permutations halve the indices on even and odd letters respectively.
The values on all other letters can be chosen arbitrarily. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WalshCost
open Real OAI.NumberTheory.HeckeWeil.AR

abbrev Mask (m : ℕ) := Fin m → ZMod 2
variable {m : ℕ}

def bit (m : ℕ) : Mask m := fun i => if i.val = 0 then 1 else 0

lemma exists_half (m : ℕ) (b : Fin 2) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, i.val % 2 = b.val → (σ i).val = i.val / 2 := by
  let T := { i : Fin m // i.val % 2 = b.val }
  let f (i : T) : Fin m := ⟨i.val.val / 2, by omega⟩
  have hf : Function.Injective f := by
    intro i j e
    have := congrArg Fin.val e
    simp only [f] at this
    apply Subtype.ext
    apply Fin.ext
    omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective hf
  exact ⟨σ, fun i h => congrArg Fin.val (hσ ⟨i, h⟩)⟩

def shrink (m : ℕ) (b : Fin 2) := (exists_half m b).choose

structure Menu (cost : Mask m → ℝ) (η : ℝ) : Prop where
  nn : 0 ≤ η
  pos (x) : 0 ≤ cost x
  sub (x y) : cost (x + y) ^ 2 ≤ cost x ^ 2 + cost y ^ 2
  zero : cost 0 = 0
  one : cost (bit m) ≤ η
  split (b : Fin 2) (x) : cost x ≤ cost (x ∘ (shrink m b).symm) + 2 * η

namespace Menu
variable {cost : Mask m → ℝ} {η : ℝ} (h : Menu cost η)

include h
private lemma partial_bound (n : ℕ) (x : Mask m) (hx : ∀ i, 2 ^ n ≤ i.val → x i = 0) :
    cost x + 8 * η ≤ 9 * √(2 ^ n) * η := by
  induction n generalizing x with
  | zero =>
    have u : cost x ≤ η := by
      by_cases e : x = 0
      · rw [e]; exact h.zero.trans_le h.nn
      suffices x = bit m by rw [this]; exact h.one
      funext i
      by_cases z : i.val = 0
      · have d : x i ≠ 0 := by
          intro hi
          apply e
          ext1 j
          by_cases b : j = i
          · exact b.symm ▸ hi
          · exact hx _ (by simp; omega)
        have g := (by decide : ∀ z : ZMod 2, z≠0 → z = 1) (x i) d
        simp [bit, z, g]
      · simp [bit, z, hx i (by simp; omega)]
    rw [pow_zero, sqrt_one]
    linarith
  | succ n ih =>
    let part (b : Fin 2) : Mask m := fun i => if i.val%2 = b.val then x i else 0
    have halves (b : Fin 2) : cost (part b) ≤ (9 * √(2 ^ n) - 6) * η := by
      apply (h.split b _).trans
      have u := ih (part b ∘ (shrink m b).symm) (by
        intro j hj
        obtain ⟨i, rfl⟩ := (shrink m b).surjective j
        simp only [Function.comp_apply, Equiv.symm_apply_apply, part]
        split
        · rename_i hi
          have t : (shrink m b i).val = i.val / 2 := (exists_half m b).choose_spec i hi
          exact hx i (by rw [pow_succ]; omega)
        · rfl)
      linarith
    have he : part 0 + part 1 = x := by
      ext1 i
      rcases (by omega : i.val%2 = 0 ∨ i.val%2 = 1) with hi|hi <;> simp [part, hi]
    have z := h.sub (part 0) (part 1)
    rw [he] at z
    let K := (9 * √(2 ^ n) - 6) * η
    have k : 0 ≤ K := (h.pos _).trans (halves 0)
    have b : cost x ≤ √2 * K := by
      refine le_of_sq_le_sq (z.trans ((add_le_add (pow_le_pow_left₀ (h.pos _) (halves 0) 2)
        (pow_le_pow_left₀ (h.pos _) (halves 1) 2)).trans ?_)) (by positivity)
      rw [mul_pow (√2), sq_sqrt zero_le_two]
      exact le_of_eq (by unfold K; ring)
    rw [pow_succ', sqrt_mul zero_le_two]
    have v := mul_le_mul_of_nonneg_right
      (show (4 : ℝ) / 3 ≤ √2 by exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)) h.nn
    unfold K at b
    linear_combination b + 6 * v

theorem bound [NeZero m] (x : Mask m) : cost x ≤ 13 * √m * η := by
  have u := h.partial_bound (m.log2 + 1) x (fun i hi =>
    False.elim (not_le.mpr (i.isLt.trans Nat.lt_log2_self) hi))
  have md : 2 ^ (m.log2 + 1) ≤ m * 2 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (NeZero.ne m))
  have p := sqrt_le_sqrt (show (2 : ℝ) ^ (m.log2 + 1) ≤ m * 2 by exact_mod_cast md)
  rw [sqrt_mul (Nat.cast_nonneg _)] at p
  have aux : 9 * √2 ≤ (13 : ℝ) := by
    have h' : √2 ≤ (13 : ℝ) / 9 := (sqrt_le_iff).mpr (by norm_num)
    linarith
  exact ((le_add_of_nonneg_right (mul_nonneg (by norm_num) h.nn)).trans u).trans
    (mul_le_mul_of_nonneg_right (by linear_combination 9 * p + √m * aux) h.nn)

end Menu
end OAI.NumberTheory.BSD.RADCOM.WalshCost
