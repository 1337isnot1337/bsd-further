/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Determinant gluing

When the two off-diagonal blocks of a matrix are sums of outer products
indexed by modes, one may introduce a row and column for every mode.
Expanding in the newly added rows records a subset of modes, each used at
most once. For a fixed subset the determinant separates into two factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Matrix Finset
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A nonzero determinant matches each column to a distinct row
with a nonzero entry. -/
theorem matching_of_det_ne_zero {M : Matrix I I ℤ} (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm I, ∀ i, M (σ i) i ≠ 0 := by
  rw [det_apply'] at h
  obtain ⟨σ, _, hs⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨σ, ?_⟩
  intro i hi
  exact right_ne_zero_of_mul hs (prod_eq_zero (mem_univ i) hi)

/-- Rows and columns have two colors. Each column uses the data of its color,
and nonzero entries can only join like colors. A nonzero term supplies the
permutation needed to put the rows in the same order as the columns. -/
private theorem separate (M : A → B → Matrix I I ℤ) (r c : I → Bool)
    (block : ∀ a b i j,
      (M a b i j ≠ 0 → r i = c j) ∧
      (c j = true → ∀ b', M a b i j = M a b' i j) ∧
      (c j = false → ∀ a', M a b i j = M a' b i j)) :
    ∃ f : A → ℤ, ∃ g : B → ℤ, ∀ a b, (M a b).det = f a * g b := by
  by_cases z : ∀ a b, (M a b).det = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun a b => by simp [z]⟩
  push Not at z
  obtain ⟨a₀, b₀, z⟩ := z
  obtain ⟨σ, hs⟩ := matching_of_det_ne_zero z
  have keep (i) : r (σ i) = c i := (block a₀ b₀ (σ i) i).1 (hs i)
  let N a b := (M a b).submatrix σ id
  let p i := c i = true
  let q i := ¬ p i
  refine ⟨fun a => (N a b₀).toSquareBlockProp p |>.det,
    fun b => ↑((Equiv.Perm.sign σ)⁻¹ : ℤˣ) * ((N a₀ b).toSquareBlockProp q).det, ?_⟩
  intro a b
  -- After matching the colors, the two diagonal blocks depend on a and b separately.
  have entry (i j : I) := block a b (σ i) j
  have tri : ∀ i, ¬p i → ∀ j, p j → N a b i j = 0 := by
    intro i hi j hj
    by_contra hn
    exact hi ((keep i).symm.trans (((entry i j).1 hn).trans hj))
  have l : (N a b).toSquareBlockProp p = (N a b₀).toSquareBlockProp p :=
    Matrix.ext fun i j => (entry i j).2.1 j.property b₀
  have k : (N a b).toSquareBlockProp q = (N a₀ b).toSquareBlockProp q :=
    Matrix.ext fun i j => (entry i j).2.2 (Bool.eq_false_iff.mpr j.property) a₀
  have e := (N a b).twoBlockTriangular_det p tri
  rw [l, k, show (N a b).det = _ from det_permute σ (M a b)] at e
  rw [mul_left_comm, ← e, ← mul_assoc, Int.cast_id, Units.inv_mul, one_mul]

/-- For a fixed subset, use the incoming coupling on the chosen rows,
and the identity on the others. -/
def masked {R : Type} [CommRing R] (D : Matrix I I R) (U : Matrix I J R)
    (V : Matrix J I R) (s : Finset J) : Matrix (I ⊕ J) (I ⊕ J) R :=
  Matrix.of <| Sum.elim (fun a => Sum.elim (D a) (U a)) fun b =>
    if b ∈ s then Sum.elim (fun k => -V b k) (fun _ => 0)
    else Sum.elim (fun _ => 0) ((1 : Matrix J J R) b)

theorem expand {R : Type} [CommRing R] (D : Matrix I I R) (U : Matrix I J R)
    (V : Matrix J I R) (t : J → R) :
    (D + U * Matrix.of (fun i j => t i * V i j)).det =
      ∑ s : Finset J, (∏ i ∈ s, t i) * (masked D U V s).det := by
  let W := Matrix.of fun i j => t i * V i j
  rw [← sub_neg_eq_add, ← Matrix.mul_neg, ← det_fromBlocks_one₂₂]
  -- Freeze the top block. Each bottom row is a weighted coupling plus an identity row.
  let top (i : I) := Sum.elim (D i) (U i)
  let F := (detRowAlternating (n := I ⊕ J) (R := R)).toMultilinearMap.currySum top
  let coupling (j : J) := Sum.elim (fun i => -V j i) (fun _ : J => (0 : R))
  let unit (j : J) := Sum.elim (fun _ : I => (0 : R)) ((1 : Matrix J J R) j)
  let rows (j : J) := Sum.elim ((-W) j) ((1 : Matrix J J R) j)
  have h : rows = (fun j => t j • coupling j) + unit := by
    funext j k
    cases k <;> simp [rows, W, coupling, unit]
  change F rows = _
  rw [h, F.map_add_univ]
  refine sum_congr rfl fun s _ => ?_
  change _ = (∏ j ∈ s, t j) • F (s.piecewise coupling unit)
  rw [← F.map_piecewise_smul]
  exact congrArg F (funext fun j => by by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj])

/-- The diagonal block, emissions and receptions at one end. -/
structure Port (I J : Type) where
  core : Matrix I I ℤ
  emit : Matrix I J ℤ
  take : Matrix J I ℤ

namespace Port

def corePair (a b : Port I J) :=
  Matrix.fromBlocks a.core (0 : Matrix I I ℤ) 0 b.core

def inputs (color : J → Bool) (a b : Port I J) : Matrix (I ⊕ I) J ℤ :=
  Matrix.of fun i j => Sum.elim (fun k => if color j then a.emit k j else 0)
    (fun k => if color j then 0 else b.emit k j) i

def outputs (color : J → Bool) (a b : Port I J) : Matrix J (I ⊕ I) ℤ :=
  Matrix.of fun j i => Sum.elim (fun k => if color j then 0 else a.take j k)
    (fun k => if color j then b.take j k else 0) i

def term (color : J → Bool) (a b : Port I J) (s : Finset J) :=
  masked (a.corePair b) (inputs color a b) (outputs color a b) s

private theorem fixed (color : J → Bool) (s : Finset J) :
    ∃ f : Port I J → ℤ, ∃ g : Port I J → ℤ,
      ∀ a b, (term color a b s).det = f a * g b := by
  let side := Sum.elim (fun _ : I => true) (fun _ : I => false)
  let r := Sum.elim side (fun j => if j ∈ s then !color j else color j)
  let c := Sum.elim side color
  apply separate (fun a b : Port I J => term color a b s) r c
  rintro a b ((i|i)|i) ((j|j)|j)
  all_goals
    simp [term, masked, ite_apply, inputs, outputs, corePair, r, c, side, one_apply]
  all_goals grind

def join {R : Type} [CommRing R] (color : J → Bool) (a b : Port I J) (t : J → R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  (a.corePair b).map Int.cast + (inputs color a b).map Int.cast *
    Matrix.of (fun i j => t i * (outputs color a b i j : ℤ))

/-- Determinant gluing formula. Every mode occurs at most once in a term.
The two coefficient functions are integral and independent of the weights. -/
theorem glue {R : Type} [CommRing R] (color : J → Bool) (t : J → R) :
    ∃ f g : Port I J → Finset J → ℤ, ∀ a b,
      (join color a b t).det = ∑ s : Finset J, (∏ i ∈ s, t i) * ↑(f a s * g b s) := by
  choose f g h using fixed (I := I) color
  refine ⟨fun a s => f s a, fun b s => g s b, fun a b => ?_⟩
  let V := outputs color a b
  rw [join]
  have e := expand ((a.corePair b).map (Int.cast : ℤ → R))
    ((inputs color a b).map Int.cast) (V.map Int.cast) t
  refine e.trans (sum_congr rfl fun s _ => ?_)
  rw [← h]
  congr 1
  change _ = (Int.castRingHom R) (term color a b s).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [V, term, masked, ite_apply, one_apply]

end Port
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
