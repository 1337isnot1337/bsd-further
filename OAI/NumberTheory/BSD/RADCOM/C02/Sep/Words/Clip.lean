module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Contact
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Center

/-! A bounded segment endpoint with cheap requested gates. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real WalshCost

variable {D : ℕ} [NeZero D] {I : Type} [Fintype I] {H : Hall}
local notation "F" => fins D

private lemma short {X : Type*} [WBT X] {x y : X} {r : ℝ} (h : 0 ≤ r)
    (u : Axis.rate X = 1) (a : shift x (-r) ≤ y) (b : y ≤ shift x r) :
    dist x y ≤ 2 * r := by
  have l := le_inf (shift_le x (neg_nonpos.mpr h)) a
  have k := sup_le (le_shift x h) b
  rw [← dist_inf_sup]
  refine (dist_mono_right l inf_le_sup).trans ((dist_mono_left (l.trans inf_le_sup) k).trans ?_)
  rw [dist_shift_self, u, sqrt_one, abs_of_nonpos (by linarith : -r - r ≤ 0)]
  linarith

omit [NeZero D] in
lemma sqrt_dim (w : Words D) : √w.m ≤ 2 * √(log D) := by
  have c : D = 2 ^ w.m := by simpa [ZMod.card] using Fintype.card_congr w.equiv
  have k := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at k
  apply (sqrt_le_iff).mpr
  rw [show (D : ℝ) = ↑((2 : ℕ) ^ w.m) by exact_mod_cast c, Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_pow,
    sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (by linarith))]
  exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) w.m]⟩

theorem clip_contact (w : Words D) [NeZero w.m] (g : I → Gate D)
    (hi : Fintype.card I ≤ 28) {h : ℝ} (hh : 0 < h)
    (he : h * √(log D) = 0.5) (hs : h ≤ 0.00001) :
    ∃ p : Panel (Fin D), ∀ f : Fare, f.h = h → p.Gain f ∧
      ∀ {H : Hall} {s : Scene H (Fin D)}, s.Renders p →
      ∃ x y : H.Pt ((F).prod F), Capped y ∧ H.Passive y ∧
        shift y (-1e7) ≤ x ∧ x ≤ shift y 1e7 ∧
        0.15 ≤ H.dp F F F (transpose D) x ∧ ∀ i, cost x (g i) ≤ 200 * h := by
  obtain ⟨p, hp⟩ := contact (A := F) (Sum.elim (menu w) g) (by simp; omega) hh
    (by simpa [fins, Slots.of] using he) hs
  refine ⟨p, fun f hf => ⟨(hp f hf).1, ?_⟩⟩
  intro H s t
  obtain ⟨b, cb, lb, m⟩ := (hp f hf).2 t
  let x := H.cross F b
  have r := H.crossRow (d := F) F
  have ax (j) : shift x (-(100 * h)) ≤ H.act F (Sum.elim (menu w) g j) x ∧
      H.act F (Sum.elim (menu w) g j) x ≤ shift x (100 * h) := by
    unfold x
    rw [act_cross, ← r.shift_eq, ← r.shift_eq]
    exact ⟨r.mono (m j).1, r.mono (m j).2⟩
  have l : 0.2 ≤ H.dp F F F (transpose D) x := by
    rw [dp_eq, ap_cross, act_cross, (H.crossRow (d := (F).prod F) F).dist_eq]
    have e : (transpose D : ((F).prod F).GLQ) =
      SlotsLA.relabel ℚ (Equiv.prodComm ..) := LinearEquiv.ext fun _ => rfl
    rw [e, mix_relabel]
    exact lb
  have size : 1024 * (82 * √w.m) * (100 * h) ≤ 1e7 := by
    linarith only [mul_le_mul_of_nonneg_right (sqrt_dim w) hh.le, he]
  obtain ⟨y, cy, py, d⟩ := clipped w x (r.capped cb) (by positivity) size
    (fun j => ax (.inl j))
  refine ⟨(x ⊓ shift y 1e7) ⊔ shift y (-1e7), y, cy, py, le_sup_right, sup_le inf_le_right
    (monotone_shift _ (by norm_num)), (by linarith only [l, d]), fun i => ?_⟩
  have u := H.actRow (i := F) F (g i)
  unfold WalshCost.cost
  rw [u.sup, u.inf, u.shift_eq, u.shift_eq, py.act]
  exact (dist_sup_right_le ..).trans ((dist_inf_right_le ..).trans
    ((short (by positivity) (H.rate_one _) (ax (.inr i)).1 (ax (.inr i)).2).trans (by linarith)))

end OAI.NumberTheory.BSD.RADCOM.WordPanel
