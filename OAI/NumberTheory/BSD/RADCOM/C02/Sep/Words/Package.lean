module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Peel

/-! Simultaneous fresh-register bounds for the two requested gates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable {A K : ℕ} [NeZero A] [NeZero K] (q : Request)
local notation "D" => fins q.D

theorem package (a : Words A) [NeZero a.m] (k : Words K)
    (w : ∀ i, Words (q.tests i).k)
    (e : fins A ≃ (D).prod (fins K)) (c : Fin 2 → Slots)
    (s : ∀ i, fins K ≃ (fins (q.tests i).k).prod (c i))
    {h : ℝ} (hh : 0 < h) (he : h * √(log A) = 0.5) (hs : h ≤ 0.00001)
    (hk : 8200 * √k.m * h ≤ 0.03) :
    ∃ p : Panel (Fin A), ∀ f : Fare, f.h = h → p.Gain f ∧
      ∀ {H : Hall} {u : Scene H (Fin A)}, u.Renders p →
      ∃ (j : Slots) (x y : H.Pt ((D).prod j)), Capped y ∧ H.Passive y ∧
        shift y (-1e7) ≤ x ∧ x ≤ shift y 1e7 ∧
        0.12 ≤ H.dp D D j (transpose q.D) x ∧ cost x q.w.walsh ≤ 200 * h ∧
        ∀ i, H.dp (fins (q.tests i).k) D j (q.tests i).g x ≤
          200 * h + 16400 * √(w i).m * h := by
  let v : fins A ≃ (fins K).prod D := e.trans (Equiv.prodComm ..)
  let g : Option (Fin 4 ⊕ Fin 2 × Option (Fin 4)) → Gate A :=
    fun qj => Option.elim qj (embed e q.w.walsh) (Sum.elim (fun i => embed v (menu k i)) (fun ij =>
      peel e (w ij.1) (s ij.1) (q.tests ij.1).g ij.2))
  obtain ⟨p, hp⟩ := clip_contact a g (by simp) hh he hs
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H u t
  obtain ⟨x, y, cy, py, l, b, d, m⟩ := (hp f hf).2 t
  have r : RowMap (fun x : H.Pt ((fins A).prod (fins A)) => split e x) := H.permRow _
  refine ⟨_, split e x, split e y, r.capped cy, split_passive e py,
    (r.shift_eq y _).symm.trans_le (r.mono l), (r.mono b).trans_eq (r.shift_eq y _), ?_,
    (split_cost ..).trans_le (m none), ?_⟩
  · have z := control k (split v x) (show 0 ≤ 200 * h by positivity) fun i =>
      (split_cost ..).trans_le (m (some (.inl i)))
    have p := turn_le (split e x)
    have u : H.flip (split e x) = split v x :=
      (((H.faces x).perm _).perm _).ext ((H.faces x).perm _) fun _ _ => Iff.rfl
    rw [split_turn, u] at p
    rw [dp_swap] at d
    rw [dp_swap]
    change 0.15 ≤ WalshCost.turn x at d
    change 0.12 ≤ WalshCost.turn (split e x)
    linarith only [hk, z, p, d]
  · intro i
    exact (peel_bound e (w i) (s i) (q.tests i).g x (show 0 ≤ 200 * h by positivity)
      (fun j => m (some (.inr (i, j))))).trans (le_of_eq (by ring))

end OAI.NumberTheory.BSD.RADCOM.WordPanel
