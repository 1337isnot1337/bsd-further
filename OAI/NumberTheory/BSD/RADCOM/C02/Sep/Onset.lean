/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Tails
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.SwitchRate

/-!
# The first step with an unsuppressed switch

For the unpenalized gate, bring both labels to the same point one third of
the way along the board. There they form a single row of the two-wire box.
Use the finite-horizon comparison and spread the labels out again.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open QBox Real
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable (f : Fare) (R : Type) [Fintype R]

/-- A wire to each endpoint, with both choices of orientation. -/
@[instance_reducible]
def duplex : QBox (R × R) R :=
  let o : QBox R R := { C := Unit, s := fun _ => 0, col := fun _ a b => if a = b then 1 else 0 }
  let x := QBox.stack R (fun _ => o)
  x.concat (x.perm (Equiv.prodComm R R))

private lemma duplex_lit : (duplex R).Lit := by
  rintro ⟨i, j⟩
  refine ⟨_, (duplex R).column (.inl ⟨i, ()⟩), j, ?_⟩
  rintro ⟨a, b⟩
  simp [duplex, concat, stack, ite_and]

private def entry (p : Pin R) : (R × R) × (duplex R).C × R :=
  ((first p, last p), if p.1 then .inr ⟨p.2.1, ()⟩ else .inl ⟨p.2.1, ()⟩, p.2.2)

variable [Nonempty R]

lemma toll_duplex (J : ℝ) :
    f.toll R (cloud 1 0) (cloud 1 f.z) (hub J) (hub J) (penalty 0) =
      ↑(f.law.hubReal 1 ((duplex R).plant f.z) J) := by
  rw [toll, price_real _ ((duplex_lit R).full.plant _), Price.hubPrice]
  refine f.price.sc_embed (entry R) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, x, y⟩ ⟨j, u, v⟩ e
    cases i <;> cases j <;> simp [entry, first, last] at e ⊢ <;> tauto
  · rintro w ⟨i, x, y⟩ ⟨j, u, v⟩
    cases i <;> cases j <;>
      simp [gate, entry, first, last, Gen.place, QBox.plant, View.map_prod, View.map_atom, duplex] <;> grind
  · rintro ⟨i, x, y⟩ _
    cases i <;> simp [penalty, entry, plant, duplex, stack, concat, perm]
  · rintro ⟨i, x, y⟩
    cases i <;> simp [entry, first, last, Gen.tensor, plant, duplex, stack, concat, perm]
  · rintro ⟨⟨a, b⟩, ⟨x, _⟩ | ⟨x, _⟩, y⟩ h
    · refine ⟨(false, x, y), ?_⟩
      simp [Gen.tensor, plant, duplex, stack, concat] at h
      simp [entry, first, last]
      grind
    · refine ⟨(true, x, y), ?_⟩
      simp [Gen.tensor, plant, duplex, stack, concat, perm] at h
      simp [entry, first, last]
      grind

omit [Nonempty R] in
lemma spread {J r L : ℝ} (hJ : J = f.h * L ^ 10) (hl : 32 ≤ L)
    (hL : log (Nat.card R) = L) (hr : r = √L) {m : ℝ} (hm : m = f.h * r / 2) :
    f.toll R (cloud 1 0) (cloud 1 f.z) (f.port (J - m) true) (f.port (J - m) false) (penalty 0) ≤
      f.toll R (cloud 1 0) (cloud 1 f.z) (hub (J / 3)) (hub (J / 3)) (penalty 0) +
      ↑(2 * (J - m - J / 3) * L + f.h * (10 * L / L ^ 10) : ℝ) := by
  have hh := f.pos
  have hp : 0 < L := by linarith
  have hr' : r ≤ L := by rw [hr, sqrt_le_iff]; constructor <;> nlinarith
  have he : 3 * L ≤ L ^ 10 := by
    calc
      _ ≤ L ^ 2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hmid : f.h * L ^ 10 / 2 ≤ J - m - J / 3 := by
    rw [hJ, hm]; nlinarith [mul_le_mul_of_nonneg_left (show 3 * r ≤ L ^ 10 by linarith) hh.le]
  have hpos : 0 < J - m - J / 3 := lt_of_lt_of_le (by positivity) hmid
  refine (f.extend R _ _ _ _ _ _ _).trans (add_le_add le_rfl ?_)
  rw [WithBot.coe_le_coe, hL]
  change (dist (f.port (J / 3) false) _ + dist (f.port (J / 3) false) _) * L ≤ _
  rw [port_dist, port_dist, show J / 3 - (J - m) = -(J - m - J / 3) by ring,
    abs_neg, abs_of_pos hpos, neg_sq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h := (hyp_excess (h := f.h) hpos).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmid)
  have h' : f.h ^ 2 / (f.h * L ^ 10 / 2) * L ≤ f.h * (10 * L / L ^ 10) := by
    field_simp
    norm_num
  linarith [mul_le_mul_of_nonneg_right h hp.le, show 0 < f.h * (10 * L / L ^ 10) by positivity]

open Filter in
lemma board_onset : ∀ᶠ L : ℝ in atTop, ∀ (X : Type) [Fintype X] [Nonempty X],
    log (Fintype.card X) = L →
    let J := f.h * L ^ 10
    let r := √L
    f.boardPrice X J (penalty 0) (penalty (f.h * (4 * r)) ∘ not) ≤
      ↑(2 * J * L + f.w (duplex X) +
        f.h * (L ^ (1 / 4 : ℝ) + 10 * L / L ^ 10 + boardTail r (4 * r)) : ℝ) := by
  filter_upwards [f.third_rate, eventually_ge_atTop (32 : ℝ)] with L ht hl
  intro X _ _ he J r
  let m := f.h * r / 2
  have hh := f.pos
  have hp : 0 < L := by linarith
  have hr : 0 < r := sqrt_pos.mpr hp
  have hq : r ^ 2 = L := sq_sqrt hp.le
  have hL : log (Nat.card X) = L := by rwa [Nat.card_eq_fintype_card]
  have hm : 0 < m := by unfold m; positivity
  have hu := ht (duplex X) (duplex_lit X)
    (by rintro (c | c) <;> rfl) he
  have hX : 0 < (Nat.card X : ℝ) := by exact_mod_cast Nat.card_pos
  rw [Nat.card_prod, Nat.cast_mul, log_mul hX.ne' hX.ne', hL] at hu
  have low := f.spread X (J := J) rfl hl hL rfl (m := m) rfl
  rw [f.toll_duplex] at low
  have right := f.short_gate X J (J - m) true hL hr hq (m := m) rfl
    (by rw [sub_sub_cancel, abs_of_pos hm]) (4 * r)
  simp only [Bool.true_xor] at right
  refine (f.glue X J (f.port (J - m) true) (f.port (J - m) false) _ _).trans ?_
  refine (add_le_add low right).trans ?_
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  change f.law.hubReal 1 _ (J / 3) - J / 3 * (L + L) ≤ _ at hu
  linarith

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
