/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Block

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open Real (exp)
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Chosen coordinates, together with a nonempty bank separate from them. -/
structure Berth (n m : Type*) where
  emb : n ↪ m
  bank : Finset m
  nonempty : bank.Nonempty
  separate : ∀ i, emb i ∉ bank

namespace Berth
variable {m : Type*} [Fintype m] [DecidableEq m]
variable (p : Berth n m)

section
omit [DecidableEq n] [Fintype m]

def slots : Finset m := Finset.univ.map p.emb

omit [DecidableEq m] in
@[simp]
theorem mem_slots (j : m) : j ∈ p.slots ↔ ∃ i, p.emb i = j := by simp [slots]

omit [DecidableEq m] in
theorem disjoint : Disjoint p.slots p.bank := by simp [Finset.disjoint_left, p.separate]

def support := p.slots ∪ p.bank

theorem mem_support {j : m} : j ∈ p.support ↔ (∃ i, p.emb i = j) ∨ j ∈ p.bank := by simp [support]

theorem card_support : p.support.card = Fintype.card n + p.bank.card := by
  rw [support, Finset.card_union_of_disjoint p.disjoint]
  simp [slots]

abbrev Rest := {j // j ∉ p.slots}

def split : n ⊕ p.Rest ≃ m :=
  Equiv.ofBijective (Sum.elim p.emb Subtype.val) (by
    constructor
    · rintro (i | ⟨j, h⟩) (i' | ⟨k, l⟩) <;> simp
      · exact fun e => l ((p.mem_slots _).mpr ⟨i, e⟩)
      · exact fun e => h ((p.mem_slots _).mpr ⟨i', e.symm⟩)
    · intro j
      by_cases h : j ∈ p.slots
      · obtain ⟨i, rfl⟩ := (p.mem_slots j).mp h
        exact ⟨.inl i, rfl⟩
      · exact ⟨.inr ⟨j, h⟩, rfl⟩)

theorem split_symm_emb (i : n) : p.split.symm (p.emb i) = .inl i :=
  p.split.symm_apply_apply (.inl i)

theorem split_symm_rest (j : p.Rest) : p.split.symm j = .inr j := p.split.symm_apply_apply (.inr j)
end

section
omit [DecidableEq n] [Fintype m]

/-- On the reserved bank only. -/
def fund (t : ℝ) (j : p.Rest) : ℝ := if j.val ∈ p.bank then t else 0

def fill (x : n → ℝ) (t : ℝ) : m → ℝ := (Sum.elim x (p.fund t)) ∘ p.split.symm

@[simp]
theorem fill_emb (x : n → ℝ) (t : ℝ) (i : n) : p.fill x t (p.emb i) = x i := by
  simp [fill, p.split_symm_emb]

theorem fill_rest (x : n → ℝ) (t : ℝ) {j : m} (hj : j ∉ p.slots)
    : p.fill x t j = if j ∈ p.bank then t else 0 := by
  rw [fill, Function.comp_apply, p.split_symm_rest ⟨j, hj⟩]; rfl

theorem fill_out (x : n → ℝ) (t : ℝ) {j : m} (hj : j ∉ p.support) : p.fill x t j = 0 := by
  rw [support, Finset.mem_union, not_or] at hj
  rw [p.fill_rest x t hj.1, ite_eq_right hj.2]

theorem fund_add (s t : ℝ) : p.fund (s + t) = p.fund s + p.fund t := by
  ext; simp only [fund, Pi.add_apply]; split <;> simp

theorem fund_smul (s t : ℝ) : p.fund (s * t) = s • p.fund t := by ext; simp [fund]

theorem fill_add (x y : n → ℝ) (s t : ℝ) : p.fill (x + y) (s + t) = p.fill x s + p.fill y t := by
  ext; simp only [fill, Function.comp_apply, fund_add, Pi.add_apply]; cases p.split.symm _ <;> rfl

theorem fill_smul (x : n → ℝ) (s t : ℝ) : p.fill (s • x) (s * t) = s • p.fill x t := by
  ext; simp only [fill, Function.comp_apply, fund_smul, Pi.smul_apply]; cases p.split.symm _ <;> rfl

@[simp]
theorem fill_zero : p.fill 0 0 = 0 := by simpa using p.fill_smul 0 0 0
end

section
omit [DecidableEq n]

theorem sum_fund (t : ℝ) (f : ℝ → ℝ) (h : f 0 = 0) : ∑ j, f (p.fund t j) = p.bank.card * f t := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  simp only [fund, apply_ite f, h, ← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => j.val)
  · simp
  · exact fun _ _ _ _ => Subtype.ext
  · intro j hj
    exact ⟨⟨j, fun w => Finset.disjoint_left.mp p.disjoint w hj⟩, by simp [hj], rfl⟩
  · simp

theorem sum_fill (x : n → ℝ) (t : ℝ) (f : ℝ → ℝ) (h : f 0 = 0)
    : ∑ j, f (p.fill x t j) = ∑ i, f (x i) + p.bank.card * f t := by
  rw [← p.split.sum_comp, Fintype.sum_sum_type]
  simp [fill, p.sum_fund t f h]
end

section
omit [Fintype m] [DecidableEq n]

/-- Compensate log coordinates by minus their sum distributed over the bank. -/
def balance (x : n → ℝ) : m → ℝ := p.fill x (-(∑ i, x i) / p.bank.card)

theorem balance_smul (s : ℝ) (x : n → ℝ) : p.balance (s • x) = s • p.balance x := by
  simp only [balance, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_neg, mul_div_assoc,
    fill_smul]

omit [Fintype n] [DecidableEq m] in
theorem bank_pos : (0 : ℝ) < p.bank.card := by exact_mod_cast p.nonempty.card_pos

end

section
omit [DecidableEq n]

theorem sum_balance (x : n → ℝ) : ∑ j, p.balance x j = 0 := by
  rw [balance, p.sum_fill x _ (fun z => z) rfl, mul_div_cancel₀ _ p.bank_pos.ne']
  simp

theorem sq_balance (x : n → ℝ)
    : ∑ j, p.balance x j ^ 2 = ∑ i, x i ^ 2 + (∑ i, x i) ^ 2 / p.bank.card := by
  rw [balance, p.sum_fill x _ (· ^ 2) (by norm_num)]
  have := p.bank_pos
  field_simp

theorem abs_balance (x : n → ℝ) : ∑ j, |p.balance x j| = ∑ i, |x i| + |∑ i, x i| := by
  rw [balance, p.sum_fill x _ abs abs_zero, abs_div, abs_neg, abs_of_pos p.bank_pos,
    mul_div_cancel₀ _ p.bank_pos.ne']

end

/-! ## GL version -/

open SPD

def glFill (g : GL n ℝ) (t : ℝ) : GL m ℝ := glReindex p.split (glBlock g (diagE (p.fund t)).gl)

theorem glFill_val (g : GL n ℝ) (t : ℝ)
    : (p.glFill g t).val
      = (fromBlocks g.val 0 0 (diagE (p.fund t)).mat).submatrix p.split.symm p.split.symm :=
  rfl

theorem glFill_mul (g h : GL n ℝ) (s t : ℝ)
    : p.glFill (g * h) (s + t) = p.glFill g s * p.glFill h t := by
  simp only [glFill, fund_add, gl_diagE_add, ← map_mul]
  congr 1
  apply Units.ext
  simp [val_glBlock, fromBlocks_multiply]

@[simp]
theorem glFill_one : p.glFill 1 0 = 1 := by simpa using p.glFill_mul 1 1 0 0

theorem star_glFill (g : GL n ℝ) (t : ℝ) : star (p.glFill g t) = p.glFill (star g) t := by
  apply Units.ext
  rw [SPD.val_star, glFill_val, glFill_val, SPD.val_star]
  simp [fromBlocks_transpose, SPD.transpose]

theorem det_glFill (g : GL n ℝ) (t : ℝ)
    : (p.glFill g t).val.det = g.val.det * exp (p.bank.card * t) := by
  rw [glFill_val, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, mat_diagE, det_diagonal,
    ← Real.exp_sum, p.sum_fund t (fun x => x) rfl]

theorem glFill_diagE (x : n → ℝ) (t : ℝ) : p.glFill (diagE x).gl t = (diagE (p.fill x t)).gl := by
  rw [glFill, ← gl_block, ← gl_relabel, block_diagE, relabel_diagE]
  rfl

variable (g : GL n ℝ) (t : ℝ)

theorem glFill_out {i : m} (hi : i ∉ p.slots) (j : m)
    : (p.glFill g t).val i j = if i = j then exp (if i ∈ p.bank then t else 0) else 0 := by
  rw [glFill_val, submatrix_apply, p.split_symm_rest ⟨i, hi⟩]
  by_cases w : j ∈ p.slots
  · obtain ⟨k, rfl⟩ := (p.mem_slots _).mp w
    have d : i ≠ p.emb k := by rintro rfl; contradiction
    rw [split_symm_emb, ite_eq_right d]
    rfl
  · rw [p.split_symm_rest ⟨j, w⟩]
    simp [mat_diagE, diagonal_apply, fund]

def fee (g : GL n ℝ) : ℝ := - Real.log g.val.det / p.bank.card

def lift : GL n ℝ →* GL m ℝ where
  toFun g := p.glFill g (p.fee g)
  map_one' := by simp [fee]
  map_mul' g h := by
    rw [← glFill_mul, fee, Units.val_mul, det_mul,
      Real.log_mul (GeneralLinearGroup.det_ne_zero g) (GeneralLinearGroup.det_ne_zero h), neg_add,
      add_div]
    rfl

theorem lift_eq : p.lift g = p.glFill g (p.fee g) := rfl

theorem abs_det_lift : |(p.lift g).val.det| = 1 := by
  have h := abs_pos.mpr (GeneralLinearGroup.det_ne_zero g)
  rw [lift_eq, det_glFill, abs_mul, abs_of_pos (Real.exp_pos _), fee,
    mul_div_cancel₀ _ p.bank_pos.ne', Real.exp_neg, ← Real.log_abs, Real.exp_log h,
    mul_inv_cancel₀ h.ne']

theorem star_lift : star (p.lift g) = p.lift (star g) := by
  rw [lift_eq, lift_eq, star_glFill, fee, fee, SPD.val_star, det_transpose]

theorem lift_diagE (x : n → ℝ) : p.lift (diagE x).gl = (diagE (p.balance x)).gl := by
  rw [lift_eq, fee, val_gl, ← logdet, logdet_diagE, glFill_diagE]
  rfl

theorem lift_mulVec (x : n → ℝ) : (p.lift g).val *ᵥ p.fill x 0 = p.fill (g.val *ᵥ x) 0 := by
  have z : p.fund 0 = 0 := by ext; simp [fund]
  rw [lift_eq, glFill_val, fill, fill, submatrix_mulVec_equiv, z]
  simp [Function.comp_assoc, fromBlocks_mulVec]

theorem lift_entries
    {R : ℝ} (h : ∀ i j, |g.val i j| ≤ R) (hr : 1 ≤ R) (hf : exp (p.fee g) ≤ R) (i j : m)
    : |(p.lift g).val i j| ≤ R := by
  have zr : |(0 : ℝ)| ≤ R := by simpa using zero_le_one.trans hr
  rw [lift_eq, glFill_val, submatrix_apply]
  rcases p.split.symm i with i | i <;> rcases p.split.symm j with j | j
  · exact h i j
  · exact zr
  · exact zr
  · simp only [fromBlocks_apply₂₂, mat_diagE, diagonal_apply, fund]
    split_ifs <;> simp_all

end OAI.NumberTheory.RankCircuits.Berth
