/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

/--
Span the constant-one tensor by `n` pure integral tensors,
each contracting on a given stack.
-/
def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ), ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
    (∀ x, ∑ j, c j * d j x = 1)
      ∧ ∀ j, L.Pure (d j) ∧ ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2

variable {I : Type} [Fintype I]

/-- Choose signs on `s`, extended by zero. The two possible new columns
have the required cost on average by the parallelogram law. -/
private theorem tintSign [DecidableEq X] (f : I → X → ℂ) (s : Finset X)
    : ∃ σ : X → ℤ,
      (∀ x, σ x = (if x ∈ s then 1 else 0) ∨ σ x = (if x ∈ s then -1 else 0)) ∧
      ∑ i, ‖∑ x, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let τ (e : ℤ) (y : X) := σ y + if y = x then e else 0
    by_contra! bad
    have worse (e : ℤ) (he : e = 1 ∨ e = -1) := bad (τ e) (fun y => by
      by_cases hy : y = x
      · have h₀ : σ x = 0 := by simpa [hx] using hσ x
        simpa [τ, hy, h₀] using he
      · simpa [τ, hy] using hσ y)
    have p := worse 1 (Or.inl rfl)
    have m := worse (-1) (Or.inr rfl)
    simp [τ, add_mul, apply_ite Int.cast, ite_mul, Finset.sum_insert hx,
      Finset.sum_add_distrib, ← sub_eq_add_neg] at p m
    have a := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => parallelogram_law_with_norm ℂ (∑ y, σ y * f i y) (f i x))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
    linarith only [p, m, a, h]

private theorem tintMask
    [DecidableEq X] (f : I → X → ℂ) (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n)
    : ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0)
        ∧ ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    obtain ⟨e, t, ht, ht'⟩
        : ∃ (e : ℤ) (t : Finset X),
          t.card < 2 ^ n
            ∧ ∀ x, e * σ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u | u <;> simp [hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u | u <;> simp [hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons σ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j

theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) : SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩

variable {L : Layout S X} {M : Layout S Y}

/-- Sequential tinting. -/
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b)
    : SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) = (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2

theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e)
    : SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2

theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · let : Unique X := { default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim .. }
    simp

theorem tint_pi
    {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i))
    {b} (h : ∀ i, SignExpansion (D i) b)
    : SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      simp [ne_eq, hn]
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩

theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n)
    : SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv

variable {K : Type} [Field K] [Fintype S]

/--
Decompose the power of a pure tensor into polynomially many pure
indicator tensors.
-/
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ)
    : ∃ (B : Type) (_ : Fintype B),
      Fintype.card B ≤ (n + 1) ^ Fintype.card X
        ∧ ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
          (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧ (∀ i, (L.pow n).Pure (mask i))
            ∧ (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask,
    fun z => ?_, fun i => ?_, fun i z => by unfold mask; split <;> simp⟩
  · let products (counts : X → Fin (n + 1)) (s : S) :=
      ∏ x, f s x ^ (counts x).val
    have sub : Set.range g ⊆ Set.range products := by
      rintro _ ⟨z, rfl⟩
      refine ⟨wordType z, ?_⟩
      funext s
      simpa [products, wordType, Nat.card_eq_fintype_card, g] using
        Fintype.prod_fiberwise' z (f s)
    exact (Set.card_le_card sub).trans (by simpa using Fintype.card_range_le products)
  · rw [Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit, h, Finset.prod_mul_distrib, g]
    left
    rw [Finset.prod_comm]
  · refine ⟨Finset.univ, 1, fun s z => if i.val s = g z s then 1 else 0, ?_, fun z => ?_⟩
    · intro s x y e
      dsimp only
      rw [show g x s = g y s from Finset.prod_congr rfl fun j _ => hf s _ _ (e j)]
    · have eq : i = hit z ↔ ∀ s, i.val s = g z s :=
        ⟨fun e => by subst i; exact fun _ => rfl, fun e => Subtype.ext (funext e)⟩
      simp [mask, Finset.prod_boole, eq]

private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ)
    : SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)

/--
Decompose a restriction kernel at a power into a linear combination
of few digit kernels benign on a given stack: Frobenius cost at most
square root of **output** dimension.

First mask (decompose the kernel power, before applied to anything,
as a combination of pure indicator masks). Then tint with respect to
the masked input, stacked also over all output coordinates.
-/
theorem benign_power
    [Nonempty X] {m : X × Y → K} (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ)
    : ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S)
        ∧ ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
          (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y))
            ∧ ∀ b,
              ((L.pow n).prod (M.pow n)).Pure (d b)
                ∧ ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2
                  ≤ Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) := f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D, fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right ((n + 1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have cost := (h a.1 a.2).2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right] at cost
    refine le_trans ?_ (cost.trans ?_)
    · simp [D, g, mul_left_comm]
    calc
      _ ≤ ∑ _y : (Fin n → Y), ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun x _ => ?_
        rcases hd a.1 (fun j => (x j, y j)) with e | e <;> simp [g, e]
      _ = _ := by simp

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
