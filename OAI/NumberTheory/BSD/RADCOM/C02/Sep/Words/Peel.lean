module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Slot

/-! Discard the shared register after bounding its exchange cost. A one-letter
register needs no Walsh estimate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable {a d b c k j : Slots} {H : Hall} {K : ℕ} [NeZero K]

lemma control (w : Words K) (x : H.Pt ((fins K).prod j)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ i, cost x (menu w i) ≤ r) :
    turn x ≤ 41 * √w.m * r := by
  rw [turn, ← dp_swap]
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
  let u := (Equiv.refl d).prodCongr f
  let v : d.prod b ≃ (fins K).prod (d.prod c) := u.trans (swapOut ..)
  let t : d.prod b ≃ ((fins K).prod d).prod c := v.trans (Equiv.prodAssoc ..).symm
  fun p => match p with
    | none => embed t g
    | some i => embed v (menu w i)

lemma peel_bound (w : Words K) (f : b ≃ (fins K).prod c)
    (g : ((fins K).prod d).GLQ) (x : H.Pt (d.prod b)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ i, dist x (H.mix (peel w f g i) x) ≤ r) :
    H.dp (fins K) d _ g x ≤ r + 82 * √w.m * r := by
  let k := fins K
  let u : d.prod b ≃ d.prod (k.prod c) := (Equiv.refl d).prodCongr f
  let v : d.prod b ≃ k.prod (d.prod c) := u.trans (swapOut ..)
  let t : d.prod b ≃ (k.prod d).prod c := v.trans (Equiv.prodAssoc ..).symm
  let z : H.Pt (d.prod (k.prod c)) := H.perm u x
  have y : H.dp k d _ g z = H.dp k d _ g x := by
    exact dp_relabel f _ g
  have b := control w (H.perm (j := k.prod (d.prod c)) v x) hr fun i =>
    (split_cost ..).trans_le (test (some i))
  have p := fresh z g
  have l : H.perm (j := k.prod (d.prod c)) (swapOut ..) z = H.perm v x :=
    (((H.faces x).perm _).perm _).ext ((H.faces x).perm _) fun _ _ => Iff.rfl
  have m : inside z = H.perm t x :=
    (((H.faces x).perm _).perm _).ext ((H.faces x).perm _) fun _ _ => Iff.rfl
  rw [dp_swap, l, m, split_cost, y] at p
  refine p.trans (add_le_add (test none) ?_)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)

end OAI.NumberTheory.BSD.RADCOM.WordPanel
