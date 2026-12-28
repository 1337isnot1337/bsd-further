/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Peel

/-! Simultaneous fresh-register bounds for the two requested gates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

private lemma tube_dp {H : Hall} {d i k : Slots} {x y : H.Pt (d.prod i)} (p : H.Passive y)
    (g : (k.prod d).GLQ) (t : ℝ) :
    H.dp k d i g (SoftExit.tube y x t) ≤ H.dp k d i g x := by
  have a := H.apRow (d := d) (i := i) k
  have c := H.actRow (i := i) _ g
  rw [dp_eq, dp_eq]
  unfold SoftExit.tube
  rw [a.sup, a.inf, a.shift_eq, a.shift_eq, c.sup, c.inf, c.shift_eq, c.shift_eq, (p.ap _).act]
  exact (dist_sup_right_le ..).trans (dist_inf_right_le ..)

variable {K : ℕ} [NeZero K] (q : Request)
local notation "D" => fins q.D

local notation "B" => fins K

/-- Work on the product from the start. Transfer the two requested gates to
fresh registers before clipping. The center only needs to be passive on D. -/
theorem package [NeZero q.w.m] (k : Words K)
    (w : ∀ i, Words (q.tests i).k)
    (c : Fin 2 → Slots) (s : ∀ i, B ≃ (fins (q.tests i).k).prod (c i))
    {h : ℝ} (hh : 0 < h) (he : h * √(log (q.D * K : ℕ)) = 0.5) (hs : h ≤ 0.00001)
    (size : 1024 * (82 * √q.w.m) * (100 * h) ≤ 2e7) (hk : 8200 * √k.m * h ≤ 0.03) :
    ∃ p : Panel (Fin q.D × Fin K), ∀ f : Fare, f.h = h → p.Gain f ∧
      ∀ {H : Hall} {u : Scene H (Fin q.D × Fin K)}, u.Renders p →
      ∃ (x y : H.Pt ((D).prod B)), Capped y ∧ H.Passive y ∧
        shift y (-2e7) ≤ x ∧ x ≤ shift y 2e7 ∧
        (∀ u : unitInterval, 0.034 * u ≤ H.dp D D B (transpose q.D) (chord y x u)) ∧
        cost x q.w.walsh ≤ 200 * h ∧
        ∀ i, H.dp (fins (q.tests i).k) D B (q.tests i).g x ≤
          200 * h + 16400 * √(w i).m * h := by
  let v : (D).prod B ≃ (B).prod D := Equiv.prodComm ..
  let g : Fin 4 ⊕ Fin 4 ⊕ Fin 2 × Option (Fin 4) → ((D).prod B).GLQ :=
    Sum.elim (fun i => extendGL D B (menu q.w i)) (Sum.elim (fun i => embed v (menu k i))
      (fun ij => peel (w ij.1) (s ij.1) (q.tests ij.1).g ij.2))
  obtain ⟨p, hp⟩ := contact g (by simp) hh (by simpa [fins, Slots.prod, Slots.of] using he) hs
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H u t
  obtain ⟨x, cx, d, m⟩ := (hp f hf).2 t
  have sm (i) : dist x (H.mix (g i) x) ≤ 200 * h :=
    (short (by positivity) (H.rate_one _) (m i).1 (m i).2).trans (by linarith)
  -- Discarding the K factor costs at most 0.03 of the original separation.
  have l : 0.17 ≤ H.dp D D B (transpose q.D) x := by
    have z := control k (H.perm (j := (B).prod D) v x) (show 0 ≤ 200 * h by positivity)
      fun i => (split_cost ..).trans_le (sm (.inr (.inl i)))
    rw [dp_swap]
    change 0.17 ≤ turn x
    linarith only [hk, z, turn_le x, d]
  obtain ⟨y, cy, py, b⟩ := clipped q.w x cx (by positivity) size (fun j => m (.inl j))
  refine ⟨SoftExit.tube y x 2e7, y, cy, py, (SoftExit.bounds (by norm_num)).1,
    (SoftExit.bounds (by norm_num)).2, fun u => le_trans ?_ (b u), ?_, fun i => ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left l u.prop.1]
  · have a := H.actRow (i := B) D q.w.walsh
    unfold cost SoftExit.tube
    rw [a.sup, a.inf, a.shift_eq, a.shift_eq, py.act]
    exact (dist_sup_right_le ..).trans ((dist_inf_right_le ..).trans (sm (.inl 3)))
  · refine (tube_dp py _ _).trans
      ((peel_bound (w i) (s i) (q.tests i).g x (show 0 ≤ 200 * h by positivity) ?_).trans
        (le_of_eq (by ring)))
    intro j
    have b := sm (.inr (.inr (i, j)))
    simp only [g, Sum.elim_inr] at b
    exact b

end OAI.NumberTheory.BSD.RADCOM.WordPanel
