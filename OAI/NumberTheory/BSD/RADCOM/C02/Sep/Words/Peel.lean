module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Slot

/-! Expose one test register. A one-letter register needs no Walsh estimate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable {a d b c k j : Slots} {H : Hall} {K : ℕ} [NeZero K]

lemma control (w : Words K) (x : H.Pt ((fins K).prod j)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ i, cost x (menu w i) ≤ r) :
    H.dp (fins K) (fins K) _ (transpose K) x ≤ 41 * √w.m * r := by
  by_cases h : w.m = 0
  · have eq : K = 1 := by simpa [ZMod.card, h] using Fintype.card_congr w.equiv
    subst K
    have e : (transpose 1 : ((fins 1).prod (fins 1)).GLQ) = LinearEquiv.refl .. :=
      LinearEquiv.ext fun v => funext fun p => congrArg v (Subsingleton.elim _ _)
    rw [dp_eq, e, act_refl, dist_self]
    positivity
  · let : NeZero w.m := ⟨h⟩
    exact swap_control w x hr test

def peel (w : Words K) (f : b ≃ (fins K).prod c)
    (g : ((fins K).prod d).GLQ) : Option (Fin 4) → (d.prod b).GLQ :=
  fun p => match p with
    | none => embed (pair d f) g
    | some i => embed (front d f) (menu w i)

lemma peel_bound (w : Words K) (f : b ≃ (fins K).prod c)
    (g : ((fins K).prod d).GLQ) (x : H.Pt (d.prod b)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ i, dist x (H.mix (peel w f g i) x) ≤ r) :
    H.dp (fins K) d _ g x ≤ r + 82 * √w.m * r := by
  have h := fresh f x g
  rw [split_cost] at h
  refine h.trans (add_le_add (test none) ?_)
  have b := control w (H.perm (front d f) x) hr fun i =>
    (split_cost ..).trans_le (test (some i))
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)

end OAI.NumberTheory.BSD.RADCOM.WordPanel
