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
    ∃ p : Panel (Fin A), ∀ f : Fare, f.h = height A → p.Gain f ∧
      ∀ {H : Hall} {u : Scene H (Fin A)}, u.Renders p → Nonempty (Hall.Segment H q) := by
  intro A
  obtain ⟨p, hp⟩ := prepare q hd tiny sm
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H s t
  obtain ⟨j, x, z, cz, pz, l, b, d, mv, up⟩ := (hp f hf).2 t
  have fix (s : ℝ) (g) : H.act D g (shift z s) = shift z s := by
    rw [(H.actRow _ _).shift_eq, pz.act]
  have hx : x ∈ Set.Icc (shift z (-1e7)) (shift z 1e7) := ⟨l, b⟩
  obtain ⟨a, ha, pa, min⟩ := circumcenter (fix _) (fix _) hx
  let r : unitInterval := ⟨1e-6, by norm_num, by norm_num⟩
  have cap {u} (e : u ∈ Set.Icc (shift z (-1e7)) (shift z 1e7)) : Capped u :=
    (cz.shift _).of_between (cz.shift _) e.1 e.2
  refine ⟨⟨j, a, chord a x r, cap ha, cap (geoconvex_Icc _ _ ha hx r), ⟨?_, ?_⟩, pa,
    fun t i => ?_, fun t => ?_⟩⟩
  · have l : shift a (-2e7) ≤ x := (shift_mono _ ha.2).trans (by
      dsimp only; rw [shift_shift]; exact (monotone_shift _ (by norm_num)).trans hx.1)
    have h := chord_mono (shift_zero a).le l r
    rw [chord_shift, chord_same] at h
    simpa [r, shift_le_iff, show (1e-6 : ℝ) * 2e7 = 20 by norm_num] using h
  · have l : x ≤ shift a 2e7 := b.trans (le_trans
      (by dsimp only; rw [shift_shift]; exact monotone_shift _ (by norm_num)) (shift_mono _ ha.1))
    have h := chord_mono (shift_zero a).ge l r
    rw [chord_shift, chord_same] at h
    simpa [r, shift_le_iff, show (1e-6 : ℝ) * 2e7 = 20 by norm_num] using h
  · rw [chord_chord_tip]
    refine (pa.dp_chord _ _ x _).trans ((mul_le_mul_of_nonneg_left (up i) (r * t).prop.1).trans ?_)
    exact le_of_eq (by change 1e-6 * (t : ℝ) * _ = _; ring)
  · rw [chord_chord_tip]
    have k := H.dp_sub_le D (transpose q.D) x a
    rw [pa.dp, dist_comm] at k
    let y := chord a x (r * t)
    have u := min y (geoconvex_Icc _ _ ha hx _) ((1 - 1e-6 * (t : ℝ)) * dist a x +
       2 * H.dp D D j (transpose q.D) y) fun g => by
      refine (dist_triangle _ (H.act D g y) _).trans (add_le_add ?_ ?_)
      · rw [(H.actRow _ _).dist_eq, dist_comm]; exact (dist_chord_right ..).le
      · rw [dist_comm]; exact H.dist_act_le ..
    have hw : cost y q.w.walsh ≤ 1e-6 * (t : ℝ) * 0.002 := by
      unfold cost y
      rw [(H.actRow _ _).chord_eq, pa.act]
      exact (dist_chord_tip ..).trans (mul_le_mul_of_nonneg_left mv (r * t).prop.1)
    have h := swap_bound q.w y
    change 8e-9 * (t : ℝ) ≤ H.dp D D j q.w.diagonal y
    linarith only [u, hw, h, t.prop.1,
      mul_le_mul_of_nonneg_right (show 0.06 ≤ dist a x by linarith only [k, d]) t.prop.1]
end OAI.NumberTheory.BSD.RADCOM.WordPanel
