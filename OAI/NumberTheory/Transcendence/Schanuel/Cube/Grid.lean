/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => range n

/-- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n + 1)

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

lemma step_of_ne {j i : ι} (h : j ≠ i) (k : ℕ) : step i k j = 0 := ite_eq_right h

lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

lemma step_add (i : ι) (k l : ℕ) : step i (k+l) = step i k + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

lemma grid_nonempty (hn : 0 < n) : (grid ι n).Nonempty := ⟨0, zero_grid hn⟩

lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    #(grid ι n) = n ^ Fintype.card ι := by simp [grid]

lemma grid_box (hx : x ∈ grid ι n) : x ∈ box ι n :=
  mem_box.mpr fun i => (mem_grid.mp hx i).le

lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) (mem_box.mp hy i)

section Telescoping

open Function

lemma expect_reset (hn : 0 < n) (f : (ι → ℕ) → ℝ) (i : ι) :
    (𝔼 x ∈ grid ι n, f x) = 𝔼 x ∈ grid ι n, 𝔼 k ∈ range n, f (update x i k) := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k, x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t, σ (σ a) = a := by
    rintro ⟨x,k⟩ -
    simp [σ]
  have mem : ∀ a ∈ t, σ a ∈ t := by
    simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
    rintro x k ⟨hx,hk⟩
    exact ⟨fun j => by by_cases h : j = i <;> simp [h, hk, hx], hx _⟩
  rw [← expect_product']
  refine (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv (fun _ _ => rfl)).trans ?_
  simp [t, expect_product, expect_const (nonempty_range_iff.mpr hn.ne')]

lemma expect_derivative_bound (hm : 0 < m) (hn : n ≤ 2*m) (i : ι)
    {f : (ι → ℕ) → ℝ} {C : ℝ} (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m, (n:ℝ) * (f x - f (x + step i 1))| ≤ 4*C := by
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans (expect_le (grid_nonempty hm) fun x hx => ?_)
  have e (k : ℕ) : update x i k + step i 1 = update x i (k+1) := by
    ext j
    by_cases h : j = i <;> simp [h, update_of_ne, step_of_ne]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' (fun k => f (update x i k))]
  have hx' (k : ℕ) (hk : k ≤ m) : update x i k ∈ box ι m :=
    mem_box.mpr fun j => by by_cases h : j = i <;> simp [h, hk, (mem_grid.mp hx j).le]
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*m : ℝ) * (C+C) :=
      mul_le_mul (by exact_mod_cast hn)
        ((abs_sub ..).trans (add_le_add (hf _ (hx' _ (by omega))) (hf _ (hx' _ le_rfl))))
        (by positivity) (by positivity)
    _ = _ := by ring

end Telescoping

section Cells

variable {b : ℕ}

/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

lemma cell_box (hb : 0 < b) (hx : x ∈ box ι (n*b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => (Nat.div_le_div_right (mem_box.mp hx i)).trans (Nat.mul_div_cancel _ hb).le

end Cells

/-! ### Mesh sizes -/

-- The parameter r fixes the boundary once and for all, while b
-- lets us take arbitrarily many steps per boundary cell.
structure Batch where
  n : ℕ
  four : 4 ≤ n

variable (r b : Batch)

def Batch.h : ℝ := (r.n : ℝ)⁻¹
def Batch.side := r.n ^ 6
def N := r.side * b.n
def L := r.n ^ 5 * b.n
-- Trim twice the lower averaging radius to make room for the coarse
-- test at each translated site.
def core := N r b - 2 * L r b

lemma Batch.pos : 0 < r.n := by have := r.four; omega
lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos
lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real
lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast r.pos)
lemma Batch.side_pos : 0 < r.side := pow_pos r.pos _
lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos
lemma L_pos : 0 < L r b := Nat.mul_pos (pow_pos r.pos _) b.pos
lemma n_le_N : b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos
lemma four_L_le : 4 * L r b ≤ N r b := by
  rw [N, Batch.side, pow_succ', mul_assoc]
  exact Nat.mul_le_mul_right _ r.four

lemma core_twice : N r b ≤ 2*core r b := by
  have := four_L_le r b
  unfold core; omega

lemma core_L : core r b + 2 * L r b = N r b := by
  have := four_L_le r b
  unfold core; omega

lemma core_div_N : (core r b : ℝ) / (N r b) = 1 - 2 * r.h := by
  have h := r.pos_real
  have h' := b.pos_real
  rw [div_eq_iff (by exact_mod_cast (N_pos r b).ne')]
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (core_L r b)
  push_cast at he
  rw [eq_sub_of_add_eq he]
  simp only [N, L, Batch.side, Batch.h, Nat.cast_mul, Nat.cast_pow]
  field_simp

def Batch.of (k : ℕ) : Batch := ⟨k + 4, by omega⟩

open Filter Topology

lemma Batch.tendsto_h : Tendsto (fun k => (of k).h) atTop (𝓝 0) := by
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.comp
    (tendsto_add_atTop_nat 4)

abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

def boxZero : BP ι n := ⟨0, zero_box _⟩

instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

def clip (n : ℕ) (x : ι → ℕ) : BP ι n := if h : x ∈ box ι n then ⟨x, h⟩ else boxZero

lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
abbrev Boundary (r : Batch) := Option (BP ι (r.side * 2))
abbrev Hidden (r b : Batch) := BP ι (N r b)
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

def anchor (x : ι → ℕ) : Boundary ι r := some (clip _ x)

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r := anchor r (cell b.n x)

variable {r b}

/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b := ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube
