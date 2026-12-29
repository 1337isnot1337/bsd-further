/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.RankCircuits.LT.Base.Degree
import OAI.Algebra.Order.MultiplicationBounds
import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

private def closedUnitBall (X : Type) [NormedCommRing X] [NormOneClass X] [IsUltrametricDist X]
    : Subring X where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by intro; simp
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mul_mem' hx hy :=
    (norm_mul_le _ _).trans
      (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (norm_nonneg _) hy)

def Spot.int (v : Spot K r) : Subring v.F :=
  match r, v with
  | none, _ => ⊤
  | some _, _ => closedUnitBall _

def B.int (K : Type) [Field K] [NumberField K] (r : Row) : Subring (B K r) :=
  match r with
  | none => ⊤
  | some _ => closedUnitBall _

@[simp] lemma Spot.mem_int {v : Spot K (some p)} {x : v.F} : x ∈ v.int ↔ ‖x‖ ≤ 1 := by rfl
@[simp] lemma B.mem_int {x : B K (some p)} : x ∈ B.int K (some p) ↔ ‖x‖ ≤ 1 := by rfl

@[simp] lemma Spot.int_none (v : Spot K none) : v.int = ⊤ := by rfl
@[simp] lemma B.int_none : B.int K none = ⊤ := by rfl

lemma cofinite_row {P : Row → Prop} :
    (∀ᶠ r in cofinite, P r) ↔ ∀ᶠ p in cofinite, P (some p) := by
  refine ⟨(Function.Injective.tendsto_cofinite (Option.some_injective _)).eventually, fun h => ?_⟩
  rw [eventually_cofinite] at *
  exact ((h.image some).insert none).subset (by rintro (_|p) h <;> simp; exact h)

lemma cofinite_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h := (Subtype.val_injective (p:=Nat.Prime)).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  exact h.eventually (eventually_gt_atTop n)

private lemma norm_via_late (x : QB) : ∀ᶠ p in cofinite, ‖via p x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (Seed.eventual_unit x hx).mono fun _ h => h.le

lemma norm_rat_late (q : ℚ) : ∀ᶠ p : Nat.Primes in cofinite, ‖(q : ℚ_[p])‖ ≤ 1 := by
  filter_upwards [norm_via_late (q : QB)] with p hp
  rw [← norm_algebraMap' (QL p), map_ratCast]
  simpa using hp

namespace B

-- The finitely many conjugates are simultaneously integral outside a finite set of primes.
lemma diag_late (x : K) : ∀ᶠ r in cofinite, diag r x ∈ int K r := by
  apply cofinite_row.mpr
  filter_upwards [eventually_all.mpr fun a : Emb K => norm_via_late (a x)] with p hp
  simp only [mem_int, norm_le_iff, diag_apply, liftAir_some]
  exact hp

lemma int_ball : (int K (some p) : Set (B K (some p))) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

lemma int_compact : IsCompact (int K (some p) : Set (B K (some p))) := by
  rw [int_ball]; exact isCompact_closedBall _ _

lemma int_open : IsOpen (int K r : Set (B K r)) := by
  cases r
  · simp
  rw [int_ball]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

lemma int_iff {x : B K r} :
    x ∈ int K r ↔ ∀ v : Spot K r, v.read x ∈ v.int := by
  cases r <;> simp [norm_le_spots]

lemma map_int (f : K →+* L) {x : B K r} : map r f x ∈ int L r ↔ x ∈ int K r := by
  cases r <;> simp

end B

lemma Spot.int_ball (v : Spot K (some p)) : (v.int : Set v.F) = Metric.closedBall 0 1 := by
  ext; simp [Metric.mem_closedBall]

lemma Spot.int_compact (v : Spot K (some p)) : IsCompact (v.int : Set v.F) := by
  rw [int_ball]; exact isCompact_closedBall _ _

lemma Spot.int_open (v : Spot K r) : IsOpen (v.int : Set v.F) := by
  cases r
  · simp
  rw [int_ball]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
