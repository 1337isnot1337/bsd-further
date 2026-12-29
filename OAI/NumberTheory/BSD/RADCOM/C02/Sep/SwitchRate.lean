/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Signal
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear.Book

/-!
# An effective approach to volume

Adjoin a copy of every matrix unit at a low score. The unit columns make every
row move available at the center, so the shear estimate applies. The transverse
signal pays for the added columns, independently of the size of the row set.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Real Filter QBox Stamp
open scoped Topology Classical

variable (f : Fare) {A E : Type} [Fintype A] [Nonempty A] [Fintype E]

private def flipBox (x : QBox A E) (p : A × E × x.C) : ℚ := x.col p.2.2 p.1 p.2.1

omit [Nonempty A] in
private lemma adjoin_mobile (x : QBox A E) (hs : ∀ c, x.s c = 0)
    {b : ℝ} (hb : 0 ≤ b) :
    let y := x.concat ((units A E).shift (-b))
    Shear.Mobile (Tariff.cold ℚ) y.s (flipBox y) (2 * b) := by
  intro y i j
  have bounds (c : y.C) : -b ≤ y.s c ∧ y.s c ≤ 0 := by
    rcases c with c | c <;> simp [y, concat, shift, units, hs, hb]
  let M : Matrix y.C y.C ℚ := Matrix.of fun c =>
    Sum.elim (fun _ => 0) fun p : A × E => if p.1 = j then y.col c i p.2 else 0
  refine ⟨M, fun c d => ?_, fun r e c => ?_⟩
  · by_cases h : M c d = 0
    · rw [h, Tariff.scalar_zero]
      exact bot_le
    rw [Tariff.cold_scalar h, ← WithBot.coe_zero, WithBot.coe_le_coe]
    linarith [(bounds c).2, (bounds d).1]
  · rw [finsum_eq_sum_of_fintype]
    change (∑ d : x.C ⊕ A × E, M c d * y.col d r e) = _
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    by_cases h : r = j <;> simp [M, y, concat, shift, units, delta, h, flipBox, ite_and]

private lemma price_flip {x : QBox A E} (hx : x.Full) (J : ℝ) :
    Shear.q f.price (View.atom (cloud 1 f.z) E) 0 x.s (flipBox x) (hub 1) J =
      ↑(f.price.hubReal 1 (x.plant f.z) J - J * log (Nat.card A) : ℝ) := by
  rw [Shear.q, sub_eq_add_neg, WithBot.coe_add, f.price_real (hx.plant _)]
  congr 1
  refine f.price.sc_iso ((Equiv.refl A).prodCongr (Equiv.prodComm E x.C)) ?_
    (fun p => zero_add _) (fun _ => rfl)
  intro a p q
  have he : J • hub 1 = hub J := by simp [hub, ← WithLp.toLp_smul]
  have hz : cloud 1 0 = 0 := by simp [cloud]
  simp [Gen.place, QBox.plant, View.map_prod, View.map_atom, View.rel_prod, View.rel_atom,
    he, hz, and_comm]

/-- At a positive distance J from the center, a zero-score box with a witness
for every row admits an effective comparison with its limiting volume. -/
public theorem hub_error (x : QBox A E) (hx : x.Lit) (hs : ∀ c, x.s c = 0)
    {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 < J) :
    f.price.hubReal 1 (x.plant f.z) J - J * log (Nat.card A) ≤
      f.w x + f.h * ((Fintype.card E : ℝ) ^ 2 * exp (-b / f.h)) + 8 * b ^ 2 / J := by
  let y := x.concat ((units A E).shift (-b))
  have sub : x ≤ y := x.le_concat_left _
  have hy : y.Full := hx.full.mono sub
  have hxy : f.price.hubReal 1 (x.plant f.z) J ≤ f.price.hubReal 1 (y.plant f.z) J := by
    rw [← WithBot.coe_le_coe, f.price_real (hx.full.plant _), f.price_real (hy.plant _)]
    exact f.hub_pass .id sub J
  refine (sub_le_sub_right hxy _).trans ?_
  refine le_trans ?_ (add_le_add_left (f.w_add_units hx (-b)) _)
  refine ge_of_tendsto ((f.price.net_lim 1 (hy.plant f.z)).add_const (8 * b ^ 2 / J)) ?_
  filter_upwards [eventually_ge_atTop J] with H hH
  have he : ‖hub 1‖ = 1 := by simp [hub]
  have h := (Shear.estimate f.price not_false (View.separates_atom (cloud 1 f.z) E)
    .zero (adjoin_mobile x hs hb) he hJ hH).2
  rw [f.price_flip hy, f.price_flip hy, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  simpa only [Price.net, rent, Tariff.cold_c, add_zero] using h

/-- A horizon polynomial in entropy gives a sub-square-root error, uniformly
in both alphabets. -/
public theorem third_rate : ∀ᶠ L : ℝ in atTop,
    ∀ {R X : Type} [Fintype R] [Nonempty R] [Fintype X] [Nonempty X] (x : QBox R X),
    x.Lit → (∀ c, x.s c = 0) → log (Fintype.card X) = L →
    f.price.hubReal 1 (x.plant f.z) (f.h * L ^ 10 / 3) - f.h * L ^ 10 / 3 * log (Nat.card R) ≤
      f.w x + f.h * L ^ (1 / 4 : ℝ) := by
  filter_upwards [eventually_ge_atTop (96 : ℝ)] with L hL
  intro R X _ _ _ _ x hx hs he
  have hh := f.pos
  have hl : 0 < L := by linarith
  have hc : 0 < (Fintype.card X : ℝ) := by positivity
  have units_cost : (Fintype.card X : ℝ) ^ 2 * exp (-(2 * f.h * L) / f.h) = 1 := by
    rw [show -(2 * f.h * L) / f.h = -(L + L) by field_simp; ring,
      exp_neg, exp_add, ← he, exp_log hc, sq, mul_inv_cancel₀ (by positivity)]
  have shear_cost : 8 * (2 * f.h * L) ^ 2 / (f.h * L ^ 10 / 3) ≤ f.h := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = 96 / 3 * (f.h ^ 2 * L ^ 2) := by ring
      _ ≤ L ^ 8 / 3 * (f.h ^ 2 * L ^ 2) := by
        gcongr
        exact hL.trans (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 8 ≠ 0))
      _ = _ := by ring
  have hr : 2 ≤ L ^ (1 / 4 : ℝ) := by
    rw [one_div, le_rpow_inv_iff_of_pos (by norm_num) hl.le (by norm_num)]
    norm_num
    linarith
  refine (f.hub_error x hx hs (b := 2 * f.h * L) (by positivity) (by positivity)).trans ?_
  rw [units_cost, mul_one]
  linarith [mul_le_mul_of_nonneg_left hr hh.le]

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
