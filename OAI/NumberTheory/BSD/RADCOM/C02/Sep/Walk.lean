/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Exchange

/-!
# A staircase of selector comparisons

Each increase of a penalty costs a small fraction of a switch. Use the
off-diagonal exchange to charge this fraction at the new penalties.
The remaining terms telescope.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Selector.Test

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Real
open scoped Classical

variable {X : Type} [Finite X] (D : Test X)

def mark (z : Term) (s : ℝ) : Term := (fun i => z.1 i + D.J * log s, z.2)

omit [Finite X] in
lemma eval_mark (z : Term) (s : ℝ) (p : X) :
    D.eval (D.mark z s) p = D.eval z p + D.J * log s := add_right_comm ..

omit [Finite X] in
@[simp] lemma mark_one (z : Term) : D.mark z 1 = z := by simp [mark]

private lemma partition {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (z A B T : Term)
    (ha : ∀ p, D.eval A p = D.eval z p + D.J * log x)
    (hb : ∀ p, D.eval B p = D.eval z p + D.J * log y)
    (ht : ∀ p, D.eval T p = D.eval z p + D.J * log (x + y)) (C : Bag) :
    D.cost ({A} + {B} + C) = D.cost ({T} + C) := by
  refine D.split A B T (D.J * log (x / (x + y))) (D.J * log (y / (x + y))) ?_ ?_ ?_ C
  · intro p
    rw [ha, ht, log_div hx.ne' (by positivity)]; ring
  · intro p
    rw [hb, ht, log_div hy.ne' (by positivity)]; ring
  · have hj : D.J ≠ 0 := D.pos.ne'
    rw [mul_div_cancel_left₀ _ hj, mul_div_cancel_left₀ _ hj,
      exp_log (by positivity), exp_log (by positivity), ← add_div, div_self (by positivity)]

lemma merge (z : Term) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    D.Le {D.mark z (x + y)} ({D.mark z x} + {D.mark z y}) :=
  .of_cost fun C => (D.partition hx hy z _ _ _ (D.eval_mark _ _) (D.eval_mark _ _)
    (D.eval_mark _ _) C).ge

lemma mono {x y : Term} (h : ∀ p, D.eval x p ≤ D.eval y p) : D.Le {x} {y} := by
  apply Le.of_cost
  intro C
  obtain ⟨I, _, F, rfl⟩ := bundle_onto C
  let G (z : Term) : Option I → Term := (Option.elim · z F)
  have e (z) : bundle (G z) = {z} + bundle F := by simp [bundle, G, Fintype.sum_option]
  rw [← e, ← e, cost_bundle, cost_bundle]
  apply D.p.sc_order (D.scored _) (D.scored _)
  rintro ⟨p, (_ | i)⟩ _
  · exact h _
  exact le_rfl

variable {D} {x y u v : Weights} {A B : Bag} {a : ℝ}

private lemma remove_lifts {g f b e Q b' e' : Term} (ha : 0 < a)
    (h : D.Le ({g}+{b'}) ({f}+{e'}))
    (hb : ∀ p, D.eval b' p = D.eval b p + D.J * log (1 + a))
    (he : ∀ p, D.eval e' p = D.eval e p + D.J * log (1 + a))
    (hq : ∀ p, D.eval Q p ≤ D.eval b p) :
    D.Le ({g} + {b} + {D.mark Q a}) ({f} + {e} + {D.mark e a}) := by
  have split (t t' k : Term) (ht : ∀ p, D.eval t' p = D.eval t p + D.J * log (1 + a))
      (C : Bag) : D.cost ({k} + {t} + {D.mark t a} + C) = D.cost ({k} + {t'} + C) := by
    have H := D.partition one_pos ha t t (D.mark t a) t'
      (by simp) (D.eval_mark _ _) ht ({k}+C)
    simpa only [add_comm, add_left_comm, add_assoc] using H
  refine ((Le.refl ({g} + {b})).add (D.mono (x := D.mark Q a) (y := D.mark b a)
    (fun p => by simp only [eval_mark]; exact add_le_add (hq _) le_rfl))).trans ?_
  exact (Le.of_cost (fun C => (split b b' g hb C).le)).trans
    (h.trans (Le.of_cost (fun C => (split e e' f he C).ge)))

/-- The two marginal terms are on the left of the current corner. -/
def State (D : Test X) (u v x y : Weights) (A B : Bag) : Prop :=
  D.Le (A + ({(x, v)} + {(u, y)})) (B + ({(x, y)} + {(u, v)}))

lemma State.step_right {y' : Weights} (h : D.State u v x y A B)
    (ha : 0 < a) (hu : u ≤ x) (hv : v ≤ y')
    (hy : ∀ i, y i ≤ y' i + D.J * log (1 + a)) :
    D.State u v x y' (A + {D.mark (u, v) a}) (B + {D.mark (x, y') a}) := by
  have h' := D.exchange hu hy
  rw [add_comm] at h'
  have H := remove_lifts (b := (u, y')) (e := (x, y')) (Q := (u, v))
    ha h' (fun p => (add_assoc ..).symm) (fun p => (add_assoc ..).symm)
    (fun p => add_le_add le_rfl (hv _))
  unfold State at *
  apply Le.cancel (C := {(x, y)} + {(u, y)})
  simpa only [add_assoc, add_comm, add_left_comm] using h.add H

lemma State.step_left {x' : Weights} (h : D.State u v x y A B)
    (ha : 0 < a) (hu : u ≤ x') (hv : v ≤ y)
    (hx : ∀ i, x i ≤ x' i + D.J * log (1 + a)) :
    D.State u v x' y (A + {D.mark (u, v) a}) (B + {D.mark (x', y) a}) := by
  have h' := D.exchange hx hv
  have H := remove_lifts (b := (x', v)) (e := (x', y)) (Q := (u, v))
    ha h' (fun p => add_right_comm ..) (fun p => add_right_comm ..)
    (fun p => add_le_add (hu _) le_rfl)
  unfold State at *
  apply Le.cancel (C := {(x, y)} + {(x, v)})
  simpa only [add_assoc, add_comm, add_left_comm] using h.add H

/-- One step down each axis, repeated until both penalties reach their caps. -/
lemma stairs (D : Test X) (n : ℕ) (x y : ℕ → Weights) (a : ℝ) (b : ℕ → ℝ)
    (ha : 0 < a) (hb : ∀ i, 0 < b i) (hx : Antitone x) (hy : Antitone y)
    (dx : ∀ i j, x i j ≤ x (i + 1) j + D.J * log (1 + b i))
    (dy : ∀ i j, y i j ≤ y (i + 1) j + D.J * log (1 + a))
    (P : Term)
    (start : D.Le ({(x 0, y n)} + {(x n, y 0)}) ({(x 0, y 0)} + {P})) :
    D.Le {D.mark (x n, y n) (1 + ∑ i ∈ Finset.range n, (a + b i))}
      ({P} + ∑ i ∈ Finset.range n,
        ({D.mark (x i, y (i + 1)) a} + {D.mark (x (i + 1), y (i + 1)) (b i)})) := by
  let Q := (x n, y n)
  let s (k : ℕ) := 1 + ∑ i ∈ Finset.range k, (a + b i)
  let F (i : ℕ) : Bag := {D.mark (x i, y (i + 1)) a} + {D.mark (x (i + 1), y (i + 1)) (b i)}
  have H (k) (hk : k ≤ n) : D.State (x n) (y n) (x k) (y k)
      {D.mark Q (s k)} ({P} + ∑ i ∈ Finset.range k, F i) := by
    induction k with
    | zero =>
      unfold State
      simpa only [s, Q, Finset.range_zero, Finset.sum_empty, zero_add, add_zero, mark_one,
        add_assoc, add_left_comm, add_comm] using start.append {Q}
    | succ k ih =>
      have h := (ih (Nat.le_of_succ_le hk)).step_right ha
        (hx (Nat.le_of_succ_le hk)) (hy hk) (dy k)
      have h' := h.step_left (hb k) (hx hk) (hy hk) (dx k)
      have hp : 0 < s k := add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ => (add_pos ha (hb i)).le)
      have sp : s (k + 1) = s k + a + b k := by
        simp only [s, Finset.sum_range_succ, add_assoc]
      have m := (D.merge Q (add_pos hp ha) (hb k)).trans ((D.merge Q hp ha).append _)
      unfold State at *
      rw [sp, Finset.sum_range_succ]
      apply (m.append _).trans
      simpa only [F, add_assoc] using h'
  exact Le.cancel (H n le_rfl)

open OAI.NumberTheory.ExtendedRiemannHypothesis
  (expBot expBot_le_expBot scaleBot scaleBot_le_scaleBot scaleBot_coe expBot_coe)

lemma cost_mark (D : Test X) (z : Term) (r : ℝ) :
    D.cost {D.mark z r} = D.cost {z} + ↑(D.J * log r) := by
  have hs (z : Term) : D.V.Score (D.eval z) :=
    .add (.site _ fun _ _ h => congrArg z.1 (D.hx h)) (.site _ fun _ _ h => congrArg z.2 (D.hy h))
  rw [cost_single, cost_single]
  exact D.p.sc_shift (hs _) (hs _) _ (fun p _ => D.eval_mark z r p)

lemma Cover.sum {W} (h : D.Cover W) (P : Term) (A B : ℕ → Term) (n : ℕ) :
    D.mass W ({P} + ∑ i ∈ Finset.range n, ({A i} + {B i})) ≤
      D.mass W {P} + ∑ i ∈ Finset.range n, (D.mass W {A i} + D.mass W {B i}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← add_assoc (D.mass W {P})]
    exact (h.add ..).trans (add_le_add ih (h.add _ _))

lemma Cover.le {W} (h : D.Cover W) {B : Bag} {x : ℝ} :
    D.mass W B ≤ exp (x / W) ↔ D.cost B ≤ ↑x := by
  rw [mass, div_eq_inv_mul, ← expBot_coe, ← scaleBot_coe, expBot_le_expBot,
    scaleBot_le_scaleBot (inv_pos.mpr h.pos)]

lemma Cover.ge {W} (h : D.Cover W) {B : Bag} {x : ℝ} :
    exp (x / W) ≤ D.mass W B ↔ ↑x ≤ D.cost B := by
  rw [mass, div_eq_inv_mul, ← expBot_coe, ← scaleBot_coe, expBot_le_expBot,
    scaleBot_le_scaleBot (inv_pos.mpr h.pos)]

end OAI.NumberTheory.BSD.RADCOM.Sep.Selector.Test
