/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Onset
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Walk
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Stairs

/-!
# Opposite pairs lower bound

Start with two parallel wires and vary the penalties for switching at
either end, in opposite orientations. The other diagonal has a known
strictly higher cost. The selector staircase charges the difference to
partially suppressed switches. All but the first switch have a small
upper bound from short gates. The first is controlled by the desired
box volume. The finite estimate uses only wire prices and the shear
estimate for the approach to volume.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Selector Real Stair Filter
open scoped Classical

variable (f : Fare) (R : Type) [Fintype R]

private abbrev X (R : Type) := Bool × Bool × R × R

private def test {J : ℝ} (hj : 0 < J) : Test (X R) where
  p := f.price
  a := cloud 1 0
  b := hub J
  pos := by simpa [cloud, hub, abs_of_pos hj] using hj
  V := f.board R J
  x := Prod.fst
  y p := p.2.1
  hx := fun _ _ h => (Prod.mk.inj (h.1.1.1 (by simp))).1
  hy := fun _ _ h => (Prod.mk.inj (h.1.2 (by simp))).1
  sep := by
    intro p q h
    have e := Prod.mk.inj ((h (cloud 1 0)).1.1.1 (by simp))
    exact Prod.ext e.1 (Prod.ext (Prod.mk.inj ((h (hub J)).1.2 (by simp))).1
      (Prod.ext e.2 ((h (cloud 1 f.z)).1.1.2 (by simp))))

omit [Fintype R] in
private lemma length {J : ℝ} (hj : 0 < J) : (f.test R hj).J = J := by
  simp [Test.J, test, cloud, hub, abs_of_pos hj]

omit [Fintype R] in
private lemma cover {J : ℝ} (hj : 0 < J) : (f.test R hj).Cover (J + f.h) := by
  refine ⟨add_pos hj f.pos, _, ?_, ?_, ?_, f.board_width hj.le⟩
  · simp [test]
  · simp [test]
  · rintro a ⟨p, q, h⟩
    by_contra hn
    simp at hn
    exact h (by simp [test, board, hn])

/-- Only the two centers observe the selector. They can simultaneously
flip the two switches on one selected component. -/
private lemma symmetry {J : ℝ} (hj : 0 < J) (t : ℝ) :
    (f.test R hj).Le {(0, penalty t ∘ not)} {(0, penalty t)} := by
  apply Test.Le.of_cost
  intro C
  obtain ⟨I, _, F, rfl⟩ := bundle_onto C
  let G (y : Weights) : Option I → Term := (Option.elim · (0, y) F)
  have e (y) : bundle (G y) = {(0, y)} + bundle F := by simp [bundle, G, Fintype.sum_option]
  let flip (p : X R) : X R := (!p.1, !p.2.1, p.2.2)
  let d (p : X R × Option I) := (if p.2.isNone then flip p.1 else p.1, p.2)
  have inv : Function.Involutive d := by rintro ⟨p, (_ | i)⟩ <;> simp [d, flip]
  rw [← e, ← e, Test.cost_bundle, Test.cost_bundle]
  refine le_of_eq ?_
  refine f.price.sc_iso (inv.toPerm) ?_ ?_ (fun _ => rfl)
  · intro a p q
    change ((f.board R J).rel a p.1 q.1 ∧ (a ∈ {cloud 1 0, hub J} → p.2 = q.2)) ↔
      ((f.board R J).rel a (d p).1 (d q).1 ∧ (a ∈ {cloud 1 0, hub J} → p.2 = q.2))
    refine and_congr_left fun h => ?_
    have h₁ : a = cloud 1 0 → p.2 = q.2 := fun z => h (by simp [z])
    have h₂ : a = hub J → p.2 = q.2 := fun z => h (by simp [z])
    simp only [board, View.rel_sup, View.rel_copies, Finset.mem_singleton, d]
    by_cases he : p.2 = q.2
    · rw [he]; by_cases hp : q.2 = none <;> simp [flip, hp]
    have hn := mt h₁ he
    have hn' := mt h₂ he
    by_cases hp : p.2 = none <;> by_cases hq : q.2 = none <;> simp [flip, hn, hn', hp, hq]
  · rintro ⟨p, (_ | i)⟩ <;> rfl

private def x (L : ℝ) (i : ℕ) : Weights :=
  penalty (f.h * (if i = 0 then 0 else s L (i - 1)))
private def y (L : ℝ) (i : ℕ) : Weights :=
  penalty (f.h * (4 * i * r L)) ∘ not

private lemma start {J : ℝ} (hj : 0 < J) (L : ℝ) (n : ℕ) :
    (f.test R hj).Le ({(f.x L 0, f.y L n)} + {(f.x L n, f.y L 0)})
      ({(f.x L 0, f.y L 0)} + {(f.x L n, penalty (f.h * (4 * n * r L)))}) := by
  have x0 : f.x L 0 = 0 := by ext i; cases i <;> simp [x, penalty]
  have y0 : f.y L 0 = 0 := by ext i; cases i <;> simp [y, penalty]
  have hx : f.x L n ≤ 0 := by
    have := f.pos
    rintro (_ | _) <;> simp [x, penalty, s, t, r]
    split <;> positivity
  have hy : penalty (f.h * (4 * n * r L)) ≤ 0 := by
    have := f.pos
    rintro (_ | _) <;> simp [penalty, r]
    positivity
  rw [x0, y0, add_comm, add_comm {(0, 0)}]
  exact ((Test.Le.refl _).add (f.symmetry R hj _)).trans ((f.test R hj).exchange hx hy)

private def base (f : Fare) (L : ℝ) (n : ℕ) : Term :=
  (f.x L n, penalty (f.h * (4 * n * r L)))

private lemma increments {L : ℝ} (hl : 0 < L) (n : ℕ) :
    let J := f.h * j L
    let D := f.test R (show 0 < J from mul_pos f.pos (pow_pos hl _))
    let S := 1 + ∑ i ∈ Finset.range n, (a L + b L i)
    D.Le {D.mark (f.x L n, f.y L n) S}
      ({f.base L n} + ∑ i ∈ Finset.range n,
        ({D.mark (f.x L i, f.y L (i + 1)) (a L)} +
         {D.mark (f.x L (i + 1), f.y L (i + 1)) (b L i)})) := by
  intro J D S
  have hh := f.pos
  have hr : 0 < r L := sqrt_pos.mpr hl
  have hj : 0 < j L := pow_pos hl _
  have ej : D.J = J := f.length R _
  refine D.stairs n (f.x L) (f.y L) (a L) (b L) ?_ ?_ ?_ ?_ ?_ ?_ _ (f.start ..)
  · exact sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  · intro i
    apply sub_pos.mpr
    rw [one_lt_exp_iff]
    split <;> positivity
  · apply antitone_nat_of_succ_le
    intro i p
    cases p <;> cases i <;> simp [x, penalty, s, t]
    · positivity
    gcongr; linarith
  · apply antitone_nat_of_succ_le
    intro i p
    cases p <;> simp [y, penalty]
    gcongr; linarith
  · intro i p
    unfold b
    rw [ej, add_sub_cancel, log_exp]
    cases p <;> cases i <;> simp [x, J, penalty, s, t] <;> field_simp <;> nlinarith
  · intro i p
    unfold a
    rw [ej, add_sub_cancel, log_exp]
    cases p <;> simp [y, J, penalty] <;> field_simp <;> nlinarith

private lemma normalize {L : ℝ} (hl : 0 < L) (q k : ℝ) :
    let J := f.h * j L
    exp (2 * J * L / (J + f.h)) * exp ((q + j L * log k) / W L) =
    exp ((2 * J * L + f.h * q + J * log k) / (J + f.h)) := by
  intro J
  have hh := f.pos
  have hj : 0 < j L := pow_pos hl _
  rw [← exp_add]
  congr 1
  unfold J W
  field_simp
  ring

private lemma scaled {L : ℝ} (hl : 0 < L) {z : Term} (q k : ℝ)
    (h : f.boardPrice R (f.h * j L) z.1 z.2 ≤ ↑(2 * (f.h * j L) * L + f.h * q)) :
    let J := f.h * j L
    let D := f.test R (show 0 < J from mul_pos f.pos (pow_pos hl _))
    D.mass (J + f.h) {D.mark z k} ≤
      exp (2 * J * L / (J + f.h)) * exp ((q + j L * log k) / W L) := by
  intro J D
  have hp : 0 < J := mul_pos f.pos (pow_pos hl _)
  rw [f.normalize hl, (f.cover R hp).le, Test.cost_mark, Test.cost_single,
    f.length R hp, WithBot.coe_add]
  exact add_le_add h le_rfl

private lemma after_step (L : ℝ) (i : ℕ) :
    f.x L (i + 1) = penalty (f.h * s L i) ∧ f.y L (i + 1) = penalty (f.h * t L i) ∘ not :=
  by simp [x, y, t]

/-- Opposite choice of the two wires in a band costs at least a
positive multiple of the square root of the alphabet's log size. -/
public lemma cross_lower : ∀ᶠ L : ℝ in atTop, ∀ (R : Type) [Fintype R] [Nonempty R],
    log (Fintype.card R) = L → 0.22 * f.h * √L ≤ f.w (duplex R) := by
  filter_upwards [stair_gap, f.board_onset, eventually_ge_atTop (32 : ℝ)] with
    L gap onset hl R _ _ he
  by_contra! hsmall
  have hp : 0 < L := by linarith
  have hh := f.pos
  let J := f.h * j L
  have hj : 0 < J := mul_pos hh (pow_pos hp _)
  let D := f.test R hj
  let w := J + f.h
  let c := exp (2 * J * L / w)
  obtain ⟨n, hn, hgap⟩ := gap
  let S := 1 + ∑ i ∈ Finset.range n, (a L + b L i)
  let A (i) := D.mark (f.x L i, f.y L (i + 1)) (a L)
  let B (i) := D.mark (f.x L (i + 1), f.y L (i + 1)) (b L i)
  have hlo : c * exp ((Q L + j L * log S) / W L) ≤
      D.mass w {D.mark (f.x L n, f.y L n) S} := by
    unfold c w
    rw [f.normalize hp, (f.cover R hj).ge, Test.cost_mark, Test.cost_single,
      f.length R hj, WithBot.coe_add]
    refine add_le_add ?_ le_rfl
    have e : 2 * J * L + f.h * Q L = 2 * √(J ^ 2 + f.h ^ 2) * L := by
      rw [show J ^ 2 + f.h ^ 2 = f.h ^ 2 * (j L ^ 2 + 1) by unfold J; ring,
        sqrt_mul (sq_nonneg _), sqrt_sq hh.le]
      unfold J Q
      ring
    rw [e]
    exact f.board_lower R he J _ _
  have hbase : D.mass w {f.base L n} ≤ c * exp (P L n / W L) := by
    have h := f.board_suppressed R hl he false (s L (n - 1)) (t L (n - 1))
    have ht : t L (n - 1) = 4 * n * r L := by
      simp [t, Nat.cast_sub (show 1 ≤ n from hn)]
    have hb := f.scaled R hp (z := f.base L n) (P L n) 1 (by
      simpa [base, x, hn.ne', P, j, ht, r] using h)
    simpa [D, w, c] using hb
  have hv (i : ℕ) : D.mass w {B i} ≤ c * exp ((V L i + j L * log (b L i)) / W L) := by
    refine f.scaled R hp _ _ (z := (f.x L (i + 1), f.y L (i + 1))) ?_
    rw [(f.after_step L i).1, (f.after_step L i).2]
    simpa [V, j, r, Function.comp_def] using f.board_suppressed R hl he true (s L i) (t L i)
  have hu (i : ℕ) : D.mass w {A i} ≤ c * exp ((U L i + j L * log (a L)) / W L) := by
    refine f.scaled R hp _ _ (z := (f.x L i, f.y L (i + 1))) ?_
    rw [(f.after_step L i).2]
    cases i with
    | zero =>
      have ex : f.x L 0 = penalty 0 := by simp [x]
      have et : t L 0 = 4 * √L := by simp [t, r]
      rw [ex, et]
      refine (onset R he).trans (WithBot.coe_le_coe.mpr ?_)
      simp only [U, j, ite_true, et, r]
      linarith
    | succ i =>
      rw [(f.after_step L i).1]
      simpa [U, j, r, Function.comp_def] using f.board_suppressed R hl he true (s L i) (t L (i + 1))
  have cv := f.cover R hj
  apply (not_le_of_gt (mul_lt_mul_of_pos_left hgap (show 0 < c from exp_pos _)))
  refine hlo.trans (((f.increments R hp n).mass cv).trans
    ((cv.sum (f.base L n) A B n).trans ?_))
  rw [mul_add, Finset.mul_sum]
  exact add_le_add hbase (Finset.sum_le_sum fun i _ => by rw [mul_add]; exact add_le_add (hu i) (hv i))

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
