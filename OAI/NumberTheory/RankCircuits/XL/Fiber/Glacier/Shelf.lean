/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Duo
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Drift
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Branches
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests

/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)
open Filter
open scoped Topology

/-!
## Rectangle reads

A function on graph vectors and pairs of lines, additive along lines
and linear on vectors. Later we impose some equivariance relations.
We need identities specializing to the standard pair of lines, i.e.
the edge given by the identity and turn matrices.
-/

variable {q : Primes}
variable {W A : Type*} [AddCommGroup W] [AddCommGroup A]

structure Rectangle (J : AddSubgroup W) (D : W → Gq q → Gq q → A) : Prop where
  add {v w} : v ∈ J → w ∈ J → ∀ x y, D (v+w) x y = D v x y + D w x y
  chain {w} : w ∈ J → ∀ x y z, D w x y + D w y z = D w x z
  line {w} : w ∈ J → ∀ x y, (x⁻¹ * y).c = 0 → D w x y = 0

namespace Rectangle

variable {J : AddSubgroup W} {D : W → Gq q → Gq q → A}
variable (h : Rectangle J D) {v w : W}
include h

lemma zero (x y) : D 0 x y = 0 :=
  by simpa using (h.add J.zero_mem J.zero_mem x y).symm

lemma neg (hw : w ∈ J) (x y) : D (-w) x y = -D w x y := by
  rw [eq_neg_iff_add_eq_zero, ← h.add (J.neg_mem hw) hw, neg_add_cancel, h.zero]

lemma sub (hv : v ∈ J) (hw : w ∈ J) (x y) :
    D (v-w) x y = D v x y - D w x y := by
  rw [sub_eq_add_neg, h.add hv (J.neg_mem hw), h.neg hw, ← sub_eq_add_neg]

lemma nsmul (hw : w ∈ J) (n : ℕ) (x y) :
    D (n • w) x y = n • D w x y := by
  induction n with
  | zero => rw [zero_smul, zero_smul, h.zero]
  | succ n ih => rw [succ_nsmul, h.add (J.nsmul_mem hw _) hw, ih, ← succ_nsmul]

lemma rewrite_edge (hw : w ∈ J) {x y x' y'}
    (hx : Agree x x') (hy : Agree y y') :
    D w x y = D w x' y' := by
  have e := h.chain hw x y y'
  rw [h.line hw _ _ hy, add_zero] at e
  rw [e, ← h.chain hw x x' y', h.line hw _ _ hx, zero_add]

lemma diagonal (hw : w ∈ J) (t : ℚ_[q]ˣ) :
    D w (diagA t * 1) (diagA t * turn) = D w 1 turn :=
  h.rewrite_edge hw (by rw [agree_iff]; simp) (by rw [agree_iff]; simp)

lemma reverse (hw : w ∈ J) :
    D w (turn⁻¹ * 1) (turn⁻¹ * turn) = -D w 1 turn := by
  rw [mul_one, inv_mul_cancel, eq_neg_iff_add_eq_zero, h.chain hw]
  exact h.line hw _ _ (by simp)

lemma subdivide (hw : w ∈ J) (x y : ℚ_[q]) (e : x * y = 1) :
    D w ((upper x)⁻¹ * 1) ((upper x)⁻¹ * turn) +
    D w ((lower y)⁻¹ * 1) ((lower y)⁻¹ * turn) = D w 1 turn := by
  let k := (lower y)⁻¹ * 1
  rw [← h.chain hw 1 k turn]
  refine congrArg₂ _ (h.rewrite_edge hw ?_ ?_) (h.rewrite_edge hw (Agree.refl _) ?_)
  all_goals rw [agree_iff]; simp [k, inv_a, inv_b, inv_c, inv_d, e]

lemma detect (hw : w ∈ J)
    (test : ∀ k : Kq q, k.det = 1 →
      D w ((kin q k)⁻¹ * 1) ((kin q k)⁻¹ * turn) = 0)
    (x y) :
    D w x y = 0 :=
  edge_detect (D w) (h.chain hw) (h.line hw)
    (fun k hk => by simpa using test k⁻¹ (by simp [hk])) x y
end Rectangle
end OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
end
end

/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

open Auto.GL2

/-- Pair matching positive-normalized determinant to cyclotomic action. -/
abbrev Link := Duo cyclHat

variable (q : Primes)

/-- Single-slot, determinant one. -/
def slot (x : Gq q) (hx : x.det = 1) : Link :=
  ⟨hereG q x, 1, by rw [map_one, dpos_local q hx]⟩

/-- Integral version. -/
def tab (k : Kq q) (hk : k.det = 1) : Link :=
  slot q (kin q k) (by simp [hk])

/-- A matched inertia and local-unit action. -/
def tie (t : GLoc q) (ht : t ∈ inertia q) (k : Kq q)
    (e : k.det = cycl q (loc q t)) : Link :=
  ⟨hereK q k, loc q t, inertia_dpos q ht k e⟩

/-- The diagonal tie. -/
def bow (t : GLoc q) (ht : t ∈ inertia q) : Link :=
  tie q t ht (mirror q t) (det_diagA _)

/-- Frobenius lift, matched to inverse diagonal. -/
def skid : Link :=
  ⟨(hereG q (diagA (uniformizer q)))⁻¹, loc q (glide q), glide_dpos q⟩

variable {W : Type} [AddCommGroup W] [DistribMulAction Link W]

/-- Fixed by SL part of given level. -/
def Held (U : Subgroup (Kq q)) (w : W) : Prop :=
  ∀ k (e : k.det = 1), k ∈ U → tab q k e • w = w

/-- Fixed under diagonal ties with sufficiently deep diagonal. -/
def Bound (w : W) : Prop :=
  ∃ m, ∀ t (ht : t ∈ inertia q), mirror q t ∈ ball q m → bow q t ht • w = w

/-- Vanishing of all SL translates of a residue read
(with kernel `R`). -/
def invisible (R : AddSubgroup W) : AddSubgroup W where
  carrier := {w | ∀ k (e : k.det = 1), tab q k e • w ∈ R}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun hx hy k e => by rw [smul_add]; exact R.add_mem (hx k e) (hy k e)
  neg_mem' := fun hx k e => by rw [smul_neg]; exact R.neg_mem (hx k e)

/-- Expected graph space. -/
def ice (R C : AddSubgroup W) : AddSubgroup W :=
  C ⊓ invisible q R

/-- Stable under links using Galois at q. -/
def Anchored (H : AddSubgroup W) : Prop :=
  ∀ a : Link, (∃ t, a.base = loc q t) → ∀ w ∈ H, a • w ∈ H

/-- A graph rectangle with equivariance. -/
structure Channel (J : AddSubgroup W) (D : W → Gq q → Gq q → Additive ℂˣ) :
    Prop extends Rectangle J D where
  move (w : W) : w ∈ J → ∀ a : Link, ∀ g, a.ga = hereG q g →
    ∀ t ∈ inertia q, a.base = loc q t →
      ∀ x y, D (a • w) x y = D w (g⁻¹ * x) (g⁻¹ * y)
  slide (w : W) : w ∈ J → ∀ x y,
    D (skid q • w) x y =
      q.val • D w (diagA (uniformizer q) * x) (diagA (uniformizer q) * y)

/-- Geometry specifications for residue kernel `R` and Cartier space `C`,
with positive tolerance `b`. -/
structure Shelf (R C : AddSubgroup W) (b : ℕ) : Prop where
  pos : 0 < b

  anchor : Anchored q C
  residue (a : Link) (t) : a.base = loc q t → (evG q a.ga).c = 0 →
    ∀ w ∈ R, a • w ∈ R

  r_upper (w : W) (x) : slot q (upper x) (det_upper x) • w - w ∈ R
  r_inertia (w : W) (t) (ht : t ∈ inertia q) : bow q t ht • w - w ∈ R
  r_froben (w : W) : skid q • w - q.val • w ∈ R

  graph (w : W) : w ∈ ice q R C → w ≠ 0 →
    ∃ D, Channel q (ice q R C) D ∧ ∃ x y, D w x y ≠ 0

  plain (w : W) : Held q ⊤ w → b • w ∈ C
  lift (w : W) : w ∈ C → Held q (flag q 1) w →
    ∃ y ∈ C, Held q ⊤ y ∧ y - b • w ∈ R
  differences (w : W) : Bound q w →
    ∀ a : Link, a.base = 1 → evG q a.ga = 1 → (∀ l, (evG l a.ga).det = 1) →
      a • w - w ∈ C

  wild (w : W) : Held q (ball q 1) w →
    ∀ t (ht : t ∈ North.wild q), bow q t (wild_le_inertia q ht) • w - w ∈ C
  torus : ∃ (k : Kq q) (e : k.det = cycl q (loc q (tau q))),
    orderOf (GL2.map PadicInt.toZMod k) = q.val ^ 2 - 1 ∧
    ∀ w : W, Held q (ball q 1) w →
      ∑ i ∈ Finset.range (q.val + 1), tie q (tau q) (tau_mem q) k e ^ i • w ∈ C
