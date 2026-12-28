module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Package

/-! Use a common register of size K for both tests. The cost of the full
exchange uses log K, but each individual test pays only for its own factor. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable (q : Request)
local notation "D" => fins q.D

def words {n j : ℕ} (e : n = 2 ^ j) : Words n :=
  ⟨j, Fintype.equivOfCardEq (by simp [e, ZMod.card])⟩

theorem prepare {n : ℕ} (hd : q.D = 2 ^ n)
    (tiny : ∀ i, ∃ t, (q.tests i).k = 2 ^ t ∧ 10 ^ 14 * t ≤ n)
    (sm : height q.D ≤ min (eps q.p) 0.00001) :
    let A := q.D * 2 ^ (n / 10 ^ 14)
    ∃ p : Panel (Fin q.D × Fin (2 ^ (n / 10 ^ 14))), ∀ f : Fare, f.h = height A → p.Gain f ∧
      ∀ {H : Hall} {u : Scene H (Fin q.D × Fin (2 ^ (n / 10 ^ 14)))}, u.Renders p →
      ∃ (j : Slots) (x y : H.Pt ((D).prod j)), Capped y ∧ H.Passive y ∧
        shift y (-2e7) ≤ x ∧ x ≤ shift y 2e7 ∧
        (∀ u : unitInterval, 0.034 * u ≤ H.dp D D j (transpose q.D) (chord y x u)) ∧
        cost x q.w.walsh ≤ 0.002 ∧
        ∀ i, H.dp (fins (q.tests i).k) D j (q.tests i).g x ≤
          1e6 * (eps q.p / 2 + fee q.D (q.tests i).k) := by
  intro A
  let m := n / 10 ^ 14
  let K := 2 ^ m
  have dk : q.D ≤ A := Nat.le_mul_of_pos_right _ (by positivity)
  have ag : 2 ≤ A := q.ge.trans dk
  let : NeZero K := ⟨by unfold K; positivity⟩
  have d : 0 < log q.D := log_pos (by exact_mod_cast q.ge)
  have b : log q.D ≤ log A := log_le_log (by exact_mod_cast NeZero.pos q.D) (by exact_mod_cast dk)
  have a : 0 < log A := d.trans_le b
  have u : height A ≤ height q.D := by unfold height; gcongr
  have hh : height A * √(log A) = 0.5 := by
    unfold height
    have := sqrt_pos_of_pos a
    field_simp
    norm_num
  let : NeZero q.w.m := ⟨by
    intro hz
    have e : q.D = 1 := by simpa [ZMod.card, hz] using Fintype.card_congr q.w.equiv
    have := q.ge
    omega⟩
  let k := words (show K = 2 ^ m from rfl)
  have small : 8200 * √k.m * height A ≤ 0.03 := by
    have root : 1e7 * √m ≤ √n := by
      rw [le_sqrt (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity)]
      norm_num
      exact_mod_cast Nat.mul_div_le n (10 ^ 14)
    have cmp : √n ≤ 2 * √(log A) := (sqrt_dim (words hd)).trans (by gcongr)
    have h := mul_le_mul_of_nonneg_right (root.trans cmp) (height_pos ag).le
    change 8200 * √m * height A ≤ _
    linarith
  choose z hz lz using tiny
  let tests (i) := words (hz i)
  let c (i) : Slots := Slots.of (Fin (2 ^ (m - z i)))
  have split (i) : Nonempty (fins K ≃ (fins (q.tests i).k).prod (c i)) := by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    change Fintype.card (Fin K) = Fintype.card (Fin (q.tests i).k × Fin (2 ^ (m - z i)))
    simp only [Fintype.card_prod, Fintype.card_fin, hz, ← pow_add]
    rw [Nat.add_sub_of_le (by have := lz i; unfold m; omega)]
  have size : 1024 * (82 * √q.w.m) * (100 * height A) ≤ 2e7 := by
    have h : √q.w.m ≤ 2 * √(log A) := (sqrt_dim q.w).trans (by gcongr)
    linarith only [mul_le_mul_of_nonneg_right h (height_pos ag).le, hh]
  obtain ⟨p, hp⟩ := package q k tests c (fun i => (split i).some)
    (height_pos ag) hh (u.trans (le_min_iff.mp sm).2) size small
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H v r
  obtain ⟨x, y, cy, py, l, b, d, mv, t⟩ := (hp f hf).2 r
  refine ⟨_, x, y, cy, py, l, b, d, mv.trans (by linarith [(le_min_iff.mp sm).2]),
    fun i => (t i).trans ?_⟩
  have h := mul_le_mul_of_nonneg_right (sqrt_dim (tests i)) (height_pos ag).le
  have y := mul_le_mul_of_nonneg_left u (sqrt_nonneg (log (q.tests i).k))
  have p := mul_le_mul_of_nonneg_left (u.trans (le_min_iff.mp sm).1)
    (show (0 : ℝ) ≤ 500000 by norm_num)
  rw [show √(log (q.tests i).k) * height q.D = √(log (q.tests i).k) / √(log q.D) / 2 by
    unfold height; ring] at y
  rw [fee, sqrt_div (log_nonneg (by exact_mod_cast NeZero.pos (q.tests i).k))]
  have e : 0 ≤ √(log (q.tests i).k) / √(log q.D) := by positivity
  linarith only [h, y, e, p, height_pos ag]
end OAI.NumberTheory.BSD.RADCOM.WordPanel
