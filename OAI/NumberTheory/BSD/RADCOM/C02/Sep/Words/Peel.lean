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

def peel (e : a ≃ d.prod b) (w : Words K) (f : b ≃ (fins K).prod c)
    (g : ((fins K).prod d).GLQ) : Option (Fin 4) → a.GLQ :=
  let u := e.trans ((Equiv.refl d).prodCongr f)
  let v : a ≃ (fins K).prod (d.prod c) := u.trans (swapOut ..)
  let t : a ≃ ((fins K).prod d).prod c := v.trans (Equiv.prodAssoc ..).symm
  fun p => match p with
    | none => embed t g
    | some i => embed v (menu w i)

lemma peel_bound (e : a ≃ d.prod b) (w : Words K) (f : b ≃ (fins K).prod c)
    (g : ((fins K).prod d).GLQ) (x : H.Pt (a.prod j)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ i, cost x (peel e w f g i) ≤ r) :
    H.dp (fins K) d _ g (split e x) ≤ r + 82 * √w.m * r := by
  let k := fins K
  let u : a ≃ d.prod (k.prod c) := e.trans ((Equiv.refl d).prodCongr f)
  let v : a ≃ k.prod (d.prod c) := u.trans (swapOut ..)
  let t : a ≃ (k.prod d).prod c := v.trans (Equiv.prodAssoc ..).symm
  let z : H.Pt (d.prod (k.prod (c.prod j))) := H.perm
    ((u.prodCongr (.refl j)).trans ((Equiv.prodAssoc ..).trans
      ((Equiv.refl d).prodCongr (Equiv.prodAssoc ..)))) x
  have l (g) : cost (H.flip z) g = cost x (embed v g) := by
    refine (cost_relabel (Equiv.prodAssoc d c j) (split v x) _ ?_ g).trans (split_cost ..)
    exact (((H.faces x).perm _).perm _).ext (((H.faces x).perm _).perm _) fun _ _ => Iff.rfl
  have m : inside z = split t x :=
    (((H.faces x).perm _).perm _).ext ((H.faces x).perm _) fun _ _ => Iff.rfl
  have y : H.dp k d _ g z = H.dp k d _ g (split e x) := by
    refine dp_relabel ((f.prodCongr (.refl j)).trans (.prodAssoc ..)) _ _ ?_ g
    exact ((H.faces x).perm _).ext (((H.faces x).perm _).perm _) fun _ _ => Iff.rfl
  have b := control w (H.flip z) hr fun i => (l _).trans_le (test (some i))
  have p := fresh z g
  rw [dp_swap, m, split_cost] at p
  rw [← y]
  refine p.trans (add_le_add (test none) ?_)
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0 : ℝ) ≤ 2)).trans (by ring_nf; exact le_rfl)

end OAI.NumberTheory.BSD.RADCOM.WordPanel
