/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

namespace ACT.Ink

/-- Extra label and fine subdivision index; the latter picks close knots
in the X and Z boxes (relative coordinates) by coarse subdivisions. -/
abbrev Color (H U V : ℕ) := Fin H × Fin (U*V)

variable {H U V : ℕ}

variable (c : Color H U V)

def x := c.2.divNat
def z := (Fin.cast (Nat.mul_comm U V) c.2).divNat

/-- Column batch label. Paired with X knot index recovers color. -/
def left : Fin H × Fin V := (c.1, c.2.modNat)

/-- Row batch label. Paired with Z knot index recovers color. Determines
score slope by incorporating X knot index into first component. -/
def right : Fin (H + U) × Fin U :=
  (⟨c.1.val + (x c).val, Nat.add_lt_add c.1.isLt (x c).isLt⟩,
    (Fin.cast (Nat.mul_comm U V) c.2).modNat)

/-- The X and Z cells contain the same subdivision index. Their centers
are at most the sum of their half-widths apart. -/
lemma close {r : ℝ} (hr : 0 < r) :
    |knot r (x c) - knot r (z c)| ≤ r/U/2 + r/V/2 := by
  have index : (left c).2.val + V * (x c).val = (right c).2.val + U * (z c).val :=
    (Nat.mod_add_div c.2.val V).trans (Nat.mod_add_div c.2.val U).symm
  have hu : 0 < (U : ℝ) := by cash [(right c).2.isLt]
  have hv : 0 < (V : ℝ) := by cash [(left c).2.isLt]
  unfold knot
  rw [abs_le]
  constructor
  all_goals
    field_simp
    cash [index, (left c).2.isLt, (right c).2.isLt]

/-- The row label fixes the slope shared by Y and Z. -/
def slope {N : ℕ} (label : Fin N × Fin U) (r : ℝ) :=
  2 * ((label.1.val + 1/2 : ℝ) * (r/U) - r/2)

variable (r : ℝ)

def fee := knot r (x c) ^ 2

/-- For a fixed column label all tangents have the same linear correction. -/
def score (p : ℝ) :=
  tangent (knot r (x c)) p + 2 * (left c).1.val * (r/U) * p

lemma score_eq (p : ℝ) : score c r p = slope (right c) r * p - fee c r := by
  simp [score, tangent, slope, fee, right, left, knot]
  ring

variable {r c} {d : Color H U V}

lemma left_ext (e : left c = left d) (w : x c = x d) : c = d := by
  obtain ⟨h, rem⟩ := Prod.mk.inj e
  exact Prod.ext h (finProdFinEquiv.symm.injective (Prod.ext w rem))

lemma right_ext (e : right c = right d) (w : z c = z d) : c = d := by
  obtain ⟨h, rem⟩ := Prod.mk.inj e
  have u : c.2 = d.2 := by
    apply Fin.cast_injective (Nat.mul_comm U V)
    exact finProdFinEquiv.symm.injective (Prod.ext w rem)
  have v := congrArg Fin.val h
  dsimp [x] at v
  rw [u] at v
  exact Prod.ext (Fin.ext (Nat.add_right_cancel v)) u

/-- With left label fixed the score detects the color by nearest X knot. -/
lemma select {p : ℝ} (e : left c = left d) (hp : |p - knot r (x c)| < r/U/2) :
    score d r p ≤ score c r p ∧
    (score d r p = score c r p → c = d) := by
  rw [score, score, e, add_le_add_iff_right, add_left_inj]
  exact (tangent_knot hp (x d)).imp_right fun f h => left_ext e (f h)

end ACT.Ink
end OAI.NumberTheory.EllipticRank.Apex
