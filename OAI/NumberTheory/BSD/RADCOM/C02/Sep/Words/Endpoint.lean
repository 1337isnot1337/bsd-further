/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Peel

/-! Build the panel on the active factor and both requested registers.
Each gate pays only for exchanging its own register with a fresh one.
The scale and the lower bound are independent of both register sizes. -/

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
  rw [a.sup, a.inf, a.shift_eq, a.shift_eq, c.sup, c.inf, c.shift_eq, c.shift_eq, p.ap_act _]
  exact (dist_sup_right_le ..).trans (dist_inf_right_le ..)

variable {q : Request}
local notation "D" => fins q.D

private def words (q : Request) (i : Fin 2) : Words (q.tests i).k :=
  ⟨(q.tests i).pow.choose, Fintype.equivOfCardEq (by
    simpa [ZMod.card] using (q.tests i).pow.choose_spec)⟩

private def expose (q : Request) (i : Fin 2) :
    q.extra ≃ (fins (q.tests i).k).prod (fins (q.tests (1 - i)).k) := by
  refine Fin.cases (.refl _) (fun j => ?_) i
  have e : j = 0 := Subsingleton.elim ..
  subst j
  exact .prodComm _ _

private lemma fee_bound {K : ℕ} [NeZero K] (w : Words K) (sm : height q.D ≤ eps q.p) :
    200 * height q.D + 82 * √w.m * (200 * height q.D) ≤
      1e6 * (eps q.p / 2 + fee q.D K) := by
  have h := mul_le_mul_of_nonneg_right (sqrt_dim w) (height_pos q.ge).le
  have e : √(log K) * height q.D = √(log K) / √(log q.D) / 2 := by unfold height; ring
  rw [mul_assoc, e] at h
  rw [fee, sqrt_div (log_nonneg (by exact_mod_cast NeZero.pos K))]
  have pos : 0 ≤ √(log K) / √(log q.D) := by positivity
  linarith only [h, sm, pos, height_pos q.ge]

private lemma shorten {H : Hall} {a u : H.Pt q.register} (ca : Capped a) (pa : H.Passive a)
    (low : 0.2 ≤ H.dp D D q.extra (transpose q.D) u)
    (d : ∀ t : unitInterval, 0.2 * t * H.dp D D q.extra (transpose q.D) u ≤
      H.dp D D q.extra (transpose q.D) (chord a (SoftExit.tube a u 2e7) t))
    (mv : cost (SoftExit.tube a u 2e7) q.w.walsh ≤ 0.002)
    (up : ∀ i, H.dp (fins (q.tests i).k) D q.extra (q.tests i).g (SoftExit.tube a u 2e7) ≤
      1e6 * (eps q.p / 2 + fee q.D (q.tests i).k)) : Nonempty (Hall.Segment H q) := by
  let x := SoftExit.tube a u 2e7
  -- Shorten the clipped chord to fit the order window of the mesh.
  obtain ⟨l, b⟩ : shift a (-2e7) ≤ x ∧ x ≤ shift a 2e7 := SoftExit.bounds (by norm_num)
  let r : unitInterval := ⟨1e-6, by norm_num, by norm_num⟩
  have cap := geoconvex_Icc _ _ (show a ∈ Set.Icc (shift a (-2e7)) (shift a 2e7)
    from ⟨shift_le _ (by norm_num), le_shift _ (by norm_num)⟩) (show x ∈ _ from ⟨l, b⟩) r
  have cap' := (ca.shift _).of_between (ca.shift _) cap.1 cap.2
  refine ⟨⟨q.extra, a, chord a x r, ca, cap', ⟨?_, ?_⟩, pa, fun t i => ?_, fun t => ?_⟩⟩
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
    change 8e-9 * (t : ℝ) ≤ H.dp D D q.extra q.w.diagonal y
    have v : 0.2 * (1e-6 * (t : ℝ)) * H.dp D D q.extra (transpose q.D) u ≤
        H.dp D D q.extra (transpose q.D) y := d (r * t)
    linarith only [v, hw, h, t.prop.1, mul_le_mul_of_nonneg_left low t.prop.1]

theorem endpoints (sm : height q.D ≤ min (eps q.p) 0.00001) :
    ∃ p : Panel (Unit → q.register), ∀ f : Fare, f.h = height q.D → p.Works q f := by
  obtain ⟨eps', hs⟩ := le_min_iff.mp sm
  have hh := height_pos q.ge
  have he : height q.D * √(log q.D) = 0.5 := by
    have := sqrt_pos_of_pos (log_pos (show (1 : ℝ) < q.D by exact_mod_cast q.ge))
    unfold height
    field_simp
    norm_num
  let : NeZero q.w.m := ⟨by
    intro hz
    have e : q.D = 1 := by simpa [ZMod.card, hz] using Fintype.card_congr q.w.equiv
    have := q.ge
    omega⟩
  have size : 1024 * (82 * √q.w.m) * (100 * height q.D) ≤ 2e7 := by
    linarith only [mul_le_mul_of_nonneg_right (sqrt_dim q.w) hh.le, he]
  let g : Fin 4 ⊕ Fin 2 × Option (Fin 4) → q.register.GLQ :=
    Sum.elim (fun i => extendGL D q.extra (menu q.w i))
      (fun ij => peel (words q ij.1) (expose q ij.1) (q.tests ij.1).g ij.2)
  obtain ⟨p, hp⟩ := contact g (by simp) hh
    (by simpa [fins, Slots.of] using he) hs
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H s t
  obtain ⟨u, cu, dist_u, m⟩ := (hp f hf).2 t
  have bound (i) : dist u (H.mix (g i) u) ≤ 200 * height q.D :=
    (short (by positivity) (H.rate_one _) (m i).1 (m i).2).trans (by linarith)
  have low : 0.2 ≤ H.dp D D q.extra (transpose q.D) u := by rw [dp_swap]; exact dist_u
  obtain ⟨a, ca, pa, d⟩ := clipped q.w u cu (by positivity) size (fun j => m (.inl j))
  let x := SoftExit.tube a u 2e7
  have mv : cost x q.w.walsh ≤ 0.002 := by
    have r := H.actRow (i := q.extra) D q.w.walsh
    unfold cost x SoftExit.tube
    rw [r.sup, r.inf, r.shift_eq, r.shift_eq, pa.act]
    exact (dist_sup_right_le ..).trans ((dist_inf_right_le ..).trans
      ((bound (.inl 3)).trans (by linarith)))
  have up (i) : H.dp (fins (q.tests i).k) D q.extra (q.tests i).g x ≤
      1e6 * (eps q.p / 2 + fee q.D (q.tests i).k) := by
    refine (tube_dp pa _ _).trans ((peel_bound (words q i) (expose q i) (q.tests i).g u
      (show 0 ≤ 200 * height q.D by positivity) ?_).trans (fee_bound (q := q) (words q i) eps'))
    intro j
    simpa only [g, Sum.elim_inr] using bound (.inr (i, j))
  exact shorten ca pa low d mv up

end OAI.NumberTheory.BSD.RADCOM.WordPanel
