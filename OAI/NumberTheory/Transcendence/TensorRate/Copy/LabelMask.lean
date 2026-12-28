/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import Mathlib.LinearAlgebra.Lagrange

/-!
# Copying a shared label by interpolation

We keep the shared-label reduction and its two separate scales from
Cinna Davis (5ca675c00 and 59b7d5e67). The interpolation below replaces
the linear tests and two pooled quadratic tests in the earlier mask.

On the common sites we already know the letter r. To carry a second, independent
letter u across those sites, evaluate at c(u) / z^(2r). Interpolation lets each
common site test u locally. A reader with letter g contributes the
monomial z^(g²) X^g. At the evaluation point the anchor's correction leaves
a power z^((g-r)²) times a scalar independent of z. After multiplying over all
readers and coordinates, evaluation at zero keeps precisely the desired copies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask

open Tensor Finset Polynomial OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

variable {K S A B : Type} [Field K] {k n : ℕ}

private lemma sample {N : ℕ} {p : K[X]} {nodes : Fin N → K}
    (h : Function.Injective nodes) (hp : p.natDegree < N) (x : K) :
    (∑ i, p.eval (nodes i) * (Lagrange.basis univ nodes i).eval x) = p.eval x := by
  have d : p.degree < ↑(univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_rhs => rw [Lagrange.eq_interpolate h.injOn d]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]

private def gap (r g : Fin n) : ℕ := (r.val - g.val : ℤ).natAbs ^ 2

private lemma weight {z c : K} (hz : z ≠ 0) (hc : c ≠ 0) (r g : Fin n) :
    z ^ (g.val ^ 2) * (c / z ^ (2 * r.val)) ^ g.val * (z ^ (r.val ^ 2) / c ^ r.val) =
      c ^ g.val / c ^ r.val * z ^ gap r g := by
  have e : g.val ^ 2 + r.val ^ 2 = 2 * r.val * g.val + gap r g := by
    unfold gap
    zify
    rw [sq_abs]
    ring
  have pow := congrArg (z ^ ·) e
  rw [pow_add, pow_add, pow_mul] at pow
  rw [div_pow]
  field_simp
  linear_combination pow

variable [Fintype A] [Fintype B]

abbrev samples (A B : Type) [Fintype A] [Fintype B] (n : ℕ) :=
  (Fintype.card B + Fintype.card A + 1) * n

private def move (c : Fin n → K) (z : K) (r u : Fin n) := c u / z ^ (2 * r.val)

/-- One summand per grid point. The last factor belongs to the anchor o. -/
private def cell (c : Fin n → K) (p : Fin (samples A B n) → K) (z : K)
    (o : A) (r : A → Fin n) (g : B → Fin n) (u : A → Fin n) (j : Fin (samples A B n)) :=
  (∏ i, z ^ ((g i).val ^ 2) * p j ^ (g i).val) *
    (∏ i, (Lagrange.basis univ (move c z (r i)) (u i)).eval (p j)) *
    ((Lagrange.basis univ p j).eval (move c z (r o) (u o)) *
      (∏ _ : B, z ^ ((r o).val ^ 2) / c (u o) ^ (r o).val))

private lemma cell_sum {c : Fin n → K} (hc : Function.Injective c) (nz : ∀ i, c i ≠ 0)
    {p : Fin (samples A B n) → K} (hp : Function.Injective p) {z : K} (hz : z ≠ 0)
    (o : A) (r : Fin n) (g : B → Fin n) (u : A → Fin n) :
    (∑ j, cell c p z o (fun _ => r) g u j) =
      ((∏ i, c (u o) ^ (g i).val / c (u o) ^ r.val) *
        (if ∀ i, u i = u o then 1 else 0)) * z ^ (∑ i, gap r (g i)) := by
  have inj : Function.Injective (move c z r) :=
    fun _ _ h => hc (div_left_inj' (pow_ne_zero _ hz) |>.mp h)
  -- Test the second letters by their Lagrange basis at the moved nodes.
  let P : K[X] := (∏ i, C (z ^ ((g i).val ^ 2)) * X ^ (g i).val) *
    ∏ i, Lagrange.basis univ (move c z r) (u i)
  have deg : P.natDegree < samples A B n := by
    apply natDegree_mul_le.trans_lt
    apply lt_of_le_of_lt (add_le_add (natDegree_prod_le ..) (natDegree_prod_le ..))
    apply lt_of_le_of_lt (b := (∑ _ : B, n) + ∑ _ : A, n)
    · apply add_le_add
      · exact sum_le_sum fun i _ => natDegree_mul_le.trans
          (by rw [natDegree_C, zero_add, natDegree_X_pow]; exact (g i).isLt.le)
      · exact sum_le_sum fun i _ => by
          rw [Lagrange.natDegree_basis inj.injOn (mem_univ _), card_univ, Fintype.card_fin]
          omega
    · simpa [samples, add_mul] using (Fin.pos r)
  have atNode (i) :
      (Lagrange.basis univ (move c z r) (u i)).eval (move c z r (u o)) =
        if u i = u o then 1 else 0 := by
    split
    · rename_i h; rw [h]; exact Lagrange.eval_basis_self inj.injOn (mem_univ _)
    · rename_i h; exact Lagrange.eval_basis_of_ne h (mem_univ _)
  have h := sample hp deg (move c z r (u o))
  simp only [P, eval_mul, eval_prod, eval_C, eval_pow, eval_X, atNode, Fintype.prod_boole] at h
  simp only [cell, ← mul_assoc, ← sum_mul, h]
  rw [mul_right_comm, ← prod_mul_distrib, mul_right_comm, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact congrArg (· * _) (prod_congr rfl fun i _ => weight hz (nz _) r (g i))

abbrev Code (k n : ℕ) := Fin k → Fin n

abbrev rangeSize (B : Type) [Fintype B] (k n : ℕ) := (k * Fintype.card B + 1) * n ^ 2

/-- The final interpolation reads the constant term in z. -/
private def summand (c : Fin n → K) (p : Fin (samples A B n) → K) (z : Fin (rangeSize B k n) → K)
    (o : A) (r : A → Code k n) (g : B → Code k n) (u : A → Code k n)
    (t : Fin (rangeSize B k n) × Code k (samples A B n)) : K :=
  (Lagrange.basis univ z t.1).eval 0 *
    ∏ d, cell c p (z t.1) o (fun i => r i d) (fun i => g i d) (fun i => u i d) (t.2 d)

private theorem copy_sum {c : Fin n → K} (hc : Function.Injective c) (nz : ∀ i, c i ≠ 0)
    {p : Fin (samples A B n) → K} (hp : Function.Injective p)
    {z : Fin (rangeSize B k n) → K} (hz : Function.Injective z) (hz' : ∀ i, z i ≠ 0)
    (o : A) (r : Code k n) (g : B → Code k n) (u : A → Code k n) (hn : 0 < n) :
    (∑ t, summand c p z o (fun _ => r) g u t) =
      if (∀ i, g i = r) ∧ ∀ i j, u i = u j then 1 else 0 := by
  let e := ∑ d, ∑ i, gap (r d) (g i d)
  have bound : e < rangeSize B k n := by
    apply lt_of_le_of_lt (b := ∑ _ : Fin k, ∑ _ : B, n ^ 2)
    · exact sum_le_sum fun d _ => sum_le_sum fun i _ =>
        Nat.pow_le_pow_left (by have := (r d).isLt; have := (g i d).isLt; omega) _
    · simp [rangeSize, add_mul, mul_assoc, hn]
  have eq : e = 0 ↔ ∀ i, g i = r := by
    simp only [e, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
      forall_true_left, gap, sq_eq_zero_iff]
    rw [forall_comm]
    exact forall_congr' fun i => by
      rw [funext_iff]
      exact forall_congr' fun d => by omega
  let factor (d) :=
    (∏ i, c (u o d) ^ (g i d).val / c (u o d) ^ (r d).val) *
      (if ∀ i, u i d = u o d then 1 else 0)
  -- The constants in factor no longer depend on the evaluation point z.
  have test := sample (p := X ^ e) hz (by rwa [natDegree_X_pow]) 0
  simp only [eval_pow, eval_X] at test
  rw [Fintype.sum_prod_type]
  have step (i : Fin (rangeSize B k n)) :
      (∑ j, summand c p z o (fun _ => r) g u (i, j)) =
        (∏ d, factor d) * (z i ^ e * (Lagrange.basis univ z i).eval 0) := by
    simp only [summand, ← mul_sum, ← Fintype.prod_sum, cell_sum hc nz hp (hz' i)]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_comm, mul_assoc]
  simp_rw [step]
  rw [← mul_sum, test]
  by_cases h : ∀ i, g i = r
  · have same : (∀ d i, u i d = u o d) ↔ ∀ i j, u i = u j :=
      ⟨fun m i j => funext fun d => (m d i).trans (m d j).symm,
       fun m d i => congrFun (m i o) d⟩
    simp [factor, h, eq.mpr h, nz, Fintype.prod_boole, same]
  · simp [zero_pow (mt eq.mp h), h]

/-- One interpolation grid per coordinate and one for the total squared error. -/
abbrev Supply (A B : Type) [Fintype A] [Fintype B] (k n : ℕ) :=
  Fin (rangeSize B k n) × Code k (samples A B n)

lemma supply_nonempty (A B : Type) [Fintype A] [Fintype B] (k : ℕ) (hn : 0 < n) :
    Nonempty (Supply A B k n) :=
  ⟨⟨0, by unfold rangeSize; positivity⟩, fun _ => ⟨0, by unfold samples; positivity⟩⟩

lemma bits_supply (A B : Type) [Fintype A] [Fintype B] (k h : ℕ) :
    bits (Supply A B k (2 ^ h)) =
      bits (Supply A B k 1) + (k + 2) * (h : ℝ) := by
  have size (m : ℕ) :
      Fintype.card (Supply A B k m) = (k * Fintype.card B + 1) * m ^ 2 *
        ((Fintype.card B + Fintype.card A + 1) * m) ^ k := by
    simp [Supply, Code, rangeSize, samples]
  have eq : Fintype.card (Supply A B k (2 ^ h)) =
      Fintype.card (Supply A B k 1) * 2 ^ ((k + 2) * h) := by
    rw [size, size, mul_pow, mul_comm (k + 2), pow_mul, pow_add (2 ^ h)]
    ring
  rw [bits_eq, bits_eq, eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_mul (by rw [size]; positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  push_cast
  rfl

abbrev Table (A B J : Type) := (A → J) × (B → J) × (A → J)

abbrev sites (a : A → S) (b : B → S) (J : Type) : Layout S (Table A B J) :=
  (Layout.shared a J).prod ((Layout.shared b J).prod (Layout.shared a J))

private lemma legs {I J : Type} {x : I → S} {s : Set S} (h : Set.range x ⊆ s) :
    (Layout.shared x J).supp ⊆ s := by
  rintro z ⟨_, _, g⟩
  by_contra e
  exact g (fun i w => (e (h ⟨i, w.symm⟩)).elim)

private lemma nodes (K : Type) [Field K] [Infinite K] (m : ℕ) :
    ∃ f : Fin m → K, Function.Injective f ∧ ∀ i, f i ≠ 0 := by
  let R := ({0} : Set K)ᶜ
  have : Infinite R := (Set.finite_singleton _).infinite_compl.to_subtype
  let f := Infinite.natEmbedding R
  exact ⟨fun i => (f i).1, Subtype.val_injective.comp (f.injective.comp Fin.val_injective),
    fun i => (f i).2⟩

/-- A shared label on b provides a tensor that copies the first label to b
and leaves a fresh shared label on a. Only the constant first rows matter. -/
lemma supply (K : Type) [Field K] [Infinite K] (a : A → S) (b : B → S)
    (ha : Set.range a ⊆ Set.range b) (o : A) (k : ℕ) (hn : 0 < n) :
    ∃ M : Table A B (Code k n) → K,
      (Raw.label K b (Supply A B k n)).obj.Res (Raw.of (sites a b _) M).obj ∧
      ∀ r g u, M (fun _ => r, g, u) =
        if (∀ i, g i = r) ∧ ∀ i j, u i = u j then 1 else 0 := by
  obtain ⟨c, hc, nc⟩ := nodes K n
  obtain ⟨p, hp, _⟩ := nodes K (samples A B n)
  obtain ⟨z, hz, nz⟩ := nodes K (rangeSize B k n)
  let L := sites a b (Code k n)
  let F (t : Supply A B k n) (x : Table A B (Code k n)) := summand c p z o x.1 x.2.1 x.2.2 t
  -- Each summand splits over the sites, so a shared control index supplies their sum.
  have pure (t) : L.Pure (F t) := by
    refine (L.pure_const _).mul (Layout.pure_prod fun d _ => ?_)
    refine ((Layout.pure_prod fun i _ => Layout.At.pure (s := b i) ?_).mul
      (Layout.pure_prod fun i _ => Layout.At.pure (s := a i) ?_)).mul
        (Layout.At.pure (s := a o) ?_)
    · intro x y e; dsimp; rw [e.2.1 i rfl]
    · intro x y e; dsimp; rw [e.1 i rfl, e.2.2 i rfl]
    · intro x y e; dsimp; rw [e.1 o rfl, e.2.2 o rfl]
  have hs : L.supp ⊆ Set.range b :=
    (Layout.supp_prod ..).trans (Set.union_subset (legs ha)
      ((Layout.supp_prod ..).trans (Set.union_subset (legs Set.Subset.rfl) (legs ha))))
  have := supply_nonempty A B k hn
  have h := Raw.select b (Raw.one K S) (by rintro _ ⟨x, y, u⟩; exact (u trivial).elim)
    L hs F (fun t => Obj.Res.pure one_ne_zero (pure t))
  rw [Raw.one_obj, one_mul] at h
  exact ⟨_, h, fun r g u => by rw [Finset.sum_apply]; exact copy_sum hc nc hp hz nz o r g u hn⟩

end OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
