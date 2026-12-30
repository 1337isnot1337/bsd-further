/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Slant
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Grid

import all OAI.NumberTheory.RankCircuits.PriceGeometry.Slant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

variable {S : Type}

variable {t length : ℝ}

section
variable
  {K X Y : Type} [Field K]
  {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ} (p : QPrice S v na k)
  [Fintype X] [Fintype Y]

/-- The three sites lie at the prescribed fractions of one segment. -/
def ExactSegment (site : Knot → S) (τ d : ℝ) : Prop :=
  ∀ i j, p.dist (site i) (site j) = |coord τ i - coord τ j| * d

/--
A four-terminal tensor allows both a stay and a pull bound, the
latter with prescribed slope.
-/
def Routes (V : Quad X Y → K) (site : Knot → S) (t s e : ℝ) (q : Knot) : Prop :=
  ∀ (i j : Knot),
    j = i ∨ j = q
      → p.val ((Layout.wire (site i) (site j) X).prod (Layout.wire (site R) (site L) Y)) V
        ≤ ↑(p.dist (site R) (site L) * vol Y + (coord t i - coord t j) * s + e)

private lemma abs_LR (ht : t ∈ Set.Icc 0 1) (i : Knot) :
    |coord t L - coord t i| = coord t i ∧ |coord t R - coord t i| = 1 - coord t i := by
  simpa [coord, Set.mem_Icc] using coord_mem ht i

/-- Ideal-coordinate estimate when q=L or R. -/
private lemma ideal (ht : t ∈ Set.Icc 0 1)
    {s r u : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-u)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-u)*length ≤ -s))
    (i j : Knot) (hj : j = i ∨ j = q) :
    u * (|coord t q' - coord t i| * length + |coord t q - coord t j| * length) +
        r * (|coord t i - coord t j| * length) ≤
      length * u + (coord t i - coord t j) * s := by
  rw [abs_sub_comm (coord t i)]
  rcases hj with rfl | rfl
  · rcases hq with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, sub_self, abs_zero] <;> exact le_of_eq (by ring)
  · rw [sub_self, abs_zero]
    rcases hq with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩ <;>
      rw [(abs_LR ht _).1, (abs_LR ht _).2, coord]
    · linarith only [mul_le_mul_of_nonneg_right h (coord_mem ht i).1]
    · linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (coord_mem ht i).2)]

private lemma by_charge (ht : t ∈ Set.Icc 0 1) {s r : ℝ} {q q' : Knot}
    (hq : (q = L ∧ q' = R ∧ (r-vol Y)*length ≤ s) ∨
      (q = R ∧ q' = L ∧ (r-vol Y)*length ≤ -s))
    {site : Knot → S} (hn : ExactSegment p site t length)
    {V : Quad X Y → K}
    (hv : ∀ x y, p.val ((Layout.wire x y X).prod (Layout.wire (site R) (site L) Y)) V ≤
      ↑(charge p.dist x y (site q') (site q) x y (vol X) (vol Y) r))
    : Routes p V site t s 0 q := by
  intro i j hj
  refine (hv _ _).trans (WithBot.coe_le_coe.mpr ?_)
  have rl : p.dist (site R) (site L) = length := by simp [hn R L, coord]
  rw [add_zero, rl, charge, hn i i, hn j j, hn q' i, hn q j, hn i j]
  simpa only [sub_self, abs_zero, zero_mul, add_zero, mul_zero, zero_add] using
    ideal ht hq i j hj

private lemma routes_zero (site : Knot → S) (t s e : ℝ) (q : Knot) :
    Routes p (0 : Quad X Y → K) site t s e q := by
  intros i j _
  rw [p.val_zero]
  exact bot_le

private lemma routes_id (ht : t ∈ Set.Icc 0 1) [Nonempty X] {s : ℝ} {q : Knot}
    (hq : (q = L ∧ vol X * length ≤ s) ∨ (q = R ∧ vol X * length ≤ -s))
    {site : Knot → S} (hn : ExactSegment p site t length) :
    Routes p (tmul (wire X K) (wire Unit K)) site t s 0 q := by
  have hu : vol Unit = 0 := by simp [vol]
  apply by_charge p ht (r:=vol X) (q':=if q = L then R else L) _ hn
  · intro x y
    rw [p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_add, WithBot.coe_le_coe]
    unfold charge
    change p.dist _ _ * vol X + _ * vol Unit ≤ _
    rw [hu]
    linarith only [mul_nonneg (vol_nonneg X) (add_nonneg (p.dist_nonneg x x) (p.dist_nonneg y y))]
  · rcases hq with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [hu,h]

end

/-- An exact segment admits a zero-error splice at every slope. -/
lemma sparse_splice {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
    (p : QPrice S v na k) (ht : t ∈ Set.Icc 0 1)
    {site : Knot → S} (hn : ExactSegment p site t length)
    (s : ℝ) {X : Type} [Fintype X] [Nonempty X] :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
      V + V' = tmul (wire X K) (wire Y K) ∧ Sparse V ∧ Sparse V' ∧
      vol Y ≤ exp (vol X) ∧ Routes p V site t s 0 L ∧ Routes p V' site t s 0 R := by
  classical
  have hu : vol Unit ≤ exp (vol X) := by simp [vol, (exp_pos _).le]
  rcases le_or_gt (vol X * length) s with he|he
  · exact ⟨Unit, inferInstance, inferInstance, _,0, add_zero _, sparseWire, sparseZero, hu,
      routes_id p ht (.inl ⟨rfl,he⟩) hn, routes_zero p _ _ _ _ _⟩
  rcases le_or_gt (vol X * length) (-s) with he'|he'
  · exact ⟨Unit, inferInstance, inferInstance, 0,_, zero_add _, sparseZero, sparseWire, hu,
      routes_zero p _ _ _ _ _, routes_id p ht (.inr ⟨rfl,he'⟩) hn⟩
  let Q := Nat.card X
  let e : X ≃ Fin Q := Finite.equivFin X
  obtain ⟨b,hb,hp,hm⟩ := exists_level Q Nat.card_pos
    (show |s| < length * log Q by rw [mul_comm]; exact max_lt he he')
  have : Nonempty (Level Q (b+1)) := nonempty_Level (by omega)
  have : Nonempty (Level Q (b+2)) := nonempty_Level hb
  have : Nonempty (Level Q b) := nonempty_Level (by omega)
  have hQ : (Q : ℝ) = exp (vol X) := (exp_log (by exact_mod_cast Nat.card_pos)).symm
  rw [mul_comm] at hp hm
  refine ⟨Level Q (b+1), inferInstance, inferInstance, _, _, cut_sum v e,
    (sparse_cuts v e).1, (sparse_cuts v e).2, (levelVol Q _).trans hQ.le, ?_, ?_⟩
  · exact by_charge p ht (.inl ⟨rfl,rfl,hp⟩) hn (fun _ _ => estimate p (plus v e) ..)
  · exact by_charge p ht (.inr ⟨rfl,rfl,hm⟩) hn (fun _ _ => estimate_flip p (minus v e) ..)

end OAI.NumberTheory.RankCircuits.Geo
