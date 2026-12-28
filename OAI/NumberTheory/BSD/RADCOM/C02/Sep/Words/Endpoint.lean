/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Prepare

/-! Move a short distance from the passive center towards the witness. The
resulting segment fits the order window used by the mesh. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost SlotsLA

variable {q : Request}
local notation "D" => fins q.D

theorem endpoints {n : ℕ} (hd : q.D = 2 ^ n)
    (tiny : ∀ i, ∃ t, (q.tests i).k = 2 ^ t ∧ 10 ^ 14 * t ≤ n)
    (sm : height q.D ≤ min (eps q.p) 0.00001) :
    let A := q.D * 2 ^ (n / 10 ^ 14)
    ∃ p : Panel (Fin q.D × Fin (2 ^ (n / 10 ^ 14))), ∀ f : Fare, f.h = height A → p.Gain f ∧
      ∀ {H : Hall} {u : Scene H (Fin q.D × Fin (2 ^ (n / 10 ^ 14)))}, u.Renders p →
        Nonempty (Hall.Segment H q) := by
  intro A
  obtain ⟨p, hp⟩ := prepare q hd tiny sm
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H s t
  obtain ⟨j, x, a, ca, pa, l, b, d, mv, up⟩ := (hp f hf).2 t
  let r : unitInterval := ⟨1e-6, by norm_num, by norm_num⟩
  have cap := geoconvex_Icc _ _ (show a ∈ Set.Icc (shift a (-2e7)) (shift a 2e7)
    from ⟨shift_le _ (by norm_num), le_shift _ (by norm_num)⟩) (show x ∈ _ from ⟨l, b⟩) r
  refine ⟨⟨j, a, chord a x r, ca, (ca.shift _).of_between (ca.shift _) cap.1 cap.2, ⟨?_, ?_⟩, pa,
    fun t i => ?_, fun t => ?_⟩⟩
  · have h := chord_mono (shift_zero a).le l r
    rw [chord_shift, chord_same] at h
    simpa [r, shift_le_iff, show (1e-6 : ℝ) * 2e7 = 20 by norm_num] using h
  · have h := chord_mono (shift_zero a).ge b r
    rw [chord_shift, chord_same] at h
    simpa [r, shift_le_iff, show (1e-6 : ℝ) * 2e7 = 20 by norm_num] using h
  · rw [chord_chord_tip]
    refine (pa.dp_chord _ _ x _).trans ((mul_le_mul_of_nonneg_left (up i) (r * t).prop.1).trans ?_)
    exact le_of_eq (by change 1e-6 * (t : ℝ) * _ = _; ring)
  · rw [chord_chord_tip]
    let y := chord a x (r * t)
    have hw : cost y q.w.walsh ≤ 1e-6 * (t : ℝ) * 0.002 := by
      unfold cost y
      rw [(H.actRow _ _).chord_eq, pa.act]
      exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left mv (r * t).prop.1)
    have h := swap_bound q.w y
    change 8e-9 * (t : ℝ) ≤ H.dp D D j q.w.diagonal y
    have v : 0.034 * (1e-6 * (t : ℝ)) ≤ H.dp D D j (transpose q.D) y := d (r * t)
    linarith only [v, hw, h, t.prop.1]
end OAI.NumberTheory.BSD.RADCOM.WordPanel
