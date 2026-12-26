/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Order
public import OAI.NumberTheory.RankCircuits.SPD.Arrow
public import OAI.NumberTheory.RankCircuits.SPD.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)

variable {m : Type*} [Fintype m] [DecidableEq m]

@[simp]
theorem inv_one : (1 : SPD n)⁻¹ = 1 := gl_injective (by simp)

/-! ## Frames adapted to the leading block -/

omit [DecidableEq n] [DecidableEq m] in
theorem blocks_apply
    {k l : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix k n R) (B : Matrix k m R) (C : Matrix l n R) (D : Matrix l m R) (x : n → R)
    (y : m → R)
    : fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  rw [fromBlocks_mulVec]; rfl

theorem exists_frame_first {E : SPD (n ⊕ m)} {a : GL n ℝ} (ha : E.first = (1 : SPD n).pull a)
    : ∃ g : GL (n ⊕ m) ℝ,
      E = (1 : SPD (n ⊕ m)).pull g ∧ ∀ x, g.val *ᵥ Sum.elim x 0 = Sum.elim (a.val *ᵥ x) 0 := by
  obtain ⟨p, q, D, rfl⟩ := E.exists_upper
  rw [first_upper] at ha
  obtain ⟨b, rfl⟩ := q.exists_pull_one
  refine ⟨glBlock a b * upperGL D, ?_, ?_⟩
  · rw [ha, upper, ← pull_block, block_one, pull_pull]
  · simp [val_glBlock, val_upperGL, ← mulVec_mulVec, blocks_apply]

/-! ## Midpoint manufacturing -/

theorem chord_inv_half (p : SPD n) : p.chord p⁻¹ (1 / 2) = 1 := by
  simpa [chord_two] using chord_chord p 1 0 2 (1 / 2)

/-- Mix each leading direction with its own spare direction, so that the leading blocks of a
matrix and of its inverse are the same expanding diagonal. -/
theorem exists_mixed (e : n ↪ m) {b : n → ℝ} (hb : 0 ≤ b)
    : ∃ z : SPD (n ⊕ m), z.first = diagE b ∧ z⁻¹.first = diagE b := by
  have gap (i) : 0 ≤ exp (b i) - exp (-b i) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self (hb i)))
  let K : Matrix n m ℝ := .of fun i j => if j = e i then √(exp (b i) - exp (-b i)) else 0
  have hK : K * Kᵀ = diagonal fun i => exp (b i) - exp (-b i) := by
    ext i j
    by_cases ij : i = j
    · subst ij
      simp [K, Matrix.mul_apply, Real.mul_self_sqrt (gap i)]
    · simp [K, Matrix.mul_apply, ij, Ne.symm ij]
  refine ⟨(diagE b).upper 1 K, first_upper .., ext_eval fun v => ?_⟩
  rw [eval_first, eval_upper_inv, zero_sub, eval_neg, inv_one, eval_one, inv_diagE,
    dotProduct_mulVec _ Kᵀ, vecMul_transpose, mulVec_mulVec, hK, eval_diagE, eval_diagE]
  simp only [dotProduct, mulVec_diagonal, ← Finset.sum_add_distrib, Pi.neg_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

/--
Any majorant of the leading block can occur as the leading block of
*both* endpoints of a chord centered at the original, given enough spare dimension.
Choose a frame where the center is `1` and the majorant is diagonal; the endpoints are then
a mixed matrix and its inverse.
-/
theorem exists_double (e : n ↪ m) {E : SPD (n ⊕ m)} {T : SPD n} (h : E.first ≤ T)
    : ∃ x y : SPD (n ⊕ m), x.first = T ∧ y.first = T ∧ x.chord y (1 / 2) = E := by
  obtain ⟨a, b, hE, rfl⟩ := exists_flat_zero E.first T
  rw [hE, flat_le_flat_iff] at h
  obtain ⟨g, rfl, hg⟩ := exists_frame_first (hE.trans (flat_zero a))
  obtain ⟨z, hz, hz'⟩ := exists_mixed e h
  have lead {w : SPD (n ⊕ m)} (hw : w.first = diagE b) : (w.pull g).first = flat a b :=
    ext_eval fun v => by rw [eval_first, eval_pull, hg, ← eval_first, hw, flat, eval_pull]
  exact ⟨z.pull g, z⁻¹.pull g, lead hz, lead hz', by rw [← pull_chord, chord_inv_half]⟩

/-! ## Further block formulas -/

variable (p : SPD n) (q : SPD m)

theorem arrow_block (x : n → ℝ) (t : ℝ)
    : (p.block q).arrow (Sum.elim x 0) t = (p.arrow x t).block q := by
  ext (_ | _) (_ | _) <;> simp [mat_arrow, eval_block, mat_block, vecMulVec, blocks_apply]

@[fun_prop]
theorem continuous_block
    {α : Type*} [TopologicalSpace α]
    {p : α → SPD n} {q : α → SPD m} (hp : Continuous p) (hq : Continuous q)
    : Continuous fun x => (p x).block (q x) := by
  rw [← continuous_mat_iff]
  simp only [mat_block]
  fun_prop

end OAI.NumberTheory.RankCircuits.SPD
