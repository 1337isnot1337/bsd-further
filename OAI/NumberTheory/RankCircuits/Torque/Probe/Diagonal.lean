/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fourier

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectral.Shift
open Finset EC
open scoped Classical

variable {G L B K : Type*} [AddCommGroup G] (s : Shift G L B)

private def orbit : Setoid L where
  r i j := ∃ z, s.go z i = j
  iseqv := ⟨
    fun i => ⟨0, s.zero _⟩,
    by rintro _ _ ⟨z, rfl⟩; exact ⟨-z, s.undo ..⟩,
    by rintro _ _ _ ⟨z, rfl⟩ ⟨w, rfl⟩; exact ⟨w + z, s.add ..⟩
  ⟩

private abbrev Orbit := Quotient s.orbit

private def home (i : L) : s.Orbit := Quotient.mk _ i

private lemma reached (i : L) : ∃ z, s.go z (s.home i).out = i :=
  Quotient.exact (Quotient.out_eq (s.home i))

private def addr (i : L) := (s.reached i).choose

private lemma act (i : L) : s.go (s.addr i) (s.home i).out = i :=
  (s.reached i).choose_spec

variable [Field K] [DecidableEq L] (χ : Bichar G K) [Fintype G]

private def colFn (i r : L) (p : G) := ∑ z, if i = s.go z r then χ z p else 0

private lemma col_go (i r : L) (p z : G) :
    s.colFn χ (s.go z i) r p = χ z p * s.colFn χ i r p := by
  unfold colFn
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun w => ?_)
  rw [Equiv.coe_addLeft,s.add,χ.add_left]
  simp only [s.eq z (s.go z i), s.undo]
  split <;> simp

private lemma col_origin {i r : L} {p} (h : s.colFn χ i r p ≠ 0) :
    s.color i = s.color r ∧ s.colFn χ r r p ≠ 0 := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero h
  split at hz
  · subst i
    exact ⟨s.inv ..,fun e => h (by rw [col_go,e,mul_zero])⟩
  · contradiction

/-- Use one column per orbit and frequency, dropping exactly the zero columns. -/
private abbrev Ix :=
  {q : s.Orbit × G // s.colFn χ q.1.out q.1.out q.2 ≠ 0}

private def E (i : L) (q : s.Ix χ) := s.colFn χ i q.val.1.out q.val.2

private def coeff (r : s.Orbit) (p : G) (i : L) :=
  if r = s.home i then χ p (s.addr i) else 0

private def R (q : s.Ix χ) (i : L) := s.coeff χ q.val.1 q.val.2 i

variable [Fintype L] {χ} (hp : χ.Perfect)
include hp

private lemma ER (i j : L) :
    ∑ q, s.E χ i q * s.R χ q j = if i = j then (Fintype.card G : K) else 0 := by
  calc
    _ = ∑ q : s.Orbit × G, s.colFn χ i q.1.out q.2 * s.coeff χ q.1 q.2 j := by
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun q : s.Orbit × G => s.colFn χ q.1.out q.1.out q.2 ≠ 0)]
      refine (add_eq_left.mpr (sum_eq_zero fun q _ => mul_eq_zero_of_left ?_ _)).symm
      exact not_ne_iff.mp fun h => q.property (s.col_origin χ h).2
    _ = ∑ p, s.colFn χ i (s.home j).out p * χ p (s.addr j) := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp [coeff]
    _ = _ := by
      simp only [colFn, sum_mul, ite_mul, zero_mul]
      rw [sum_comm, sum_eq_single_of_mem (s.addr j) (mem_univ _)]
      · rw [s.act]
        split <;> simp [hp.orthogonal]
      · intro z _ h
        split <;> simp [hp.orthogonal, h]

omit [Fintype L] in
/-- On a surviving frequency, two addresses of the same lane give the same character. -/
private lemma row_value (q : s.Ix χ) (r : s.Orbit) (z : G) :
    s.R χ q (s.go z r.out) = if q.val.1 = r then χ q.val.2 z else 0 := by
  have home : s.home (s.go z r.out) = r :=
    (Quotient.sound (s := s.orbit) (a := r.out) ⟨z, rfl⟩).symm.trans (Quotient.out_eq r)
  rw [R, coeff, home]
  split
  · rename_i h
    subst r
    have t := s.act (s.go z q.val.1.out)
    rw [home] at t
    have d := s.col_go χ q.val.1.out q.val.1.out q.val.2 (s.addr (s.go z q.val.1.out))
    rw [t, s.col_go] at d
    rw [hp.swap q.val.2 z, hp.swap q.val.2 (s.addr _), mul_right_cancel₀ q.property d]
  · rfl

private lemma RE (q q' : s.Ix χ) :
    ∑ i, s.R χ q i * s.E χ i q' = if q = q' then (Fintype.card G : K) else 0 := by
  simp only [E, colFn, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [s.row_value hp, hp.orthogonal, ite_and, Subtype.ext_iff, Prod.ext_iff]

variable [CharZero K]

private lemma card_eq : Fintype.card L = Fintype.card (s.Ix χ) := by
  have t : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply Nat.cast_injective (R:=K)
  apply mul_right_cancel₀ t
  calc
    _ = ∑ i : L, ∑ q, s.E χ i q * s.R χ q i := by simp [s.ER hp]
    _ = ∑ q, ∑ i : L, s.R χ q i * s.E χ i q := by rw [sum_comm]; simp [mul_comm]
    _ = _ := by simp [s.RE hp]

private lemma mult (u : B × G → K) (i : L) (q : s.Ix χ) :
    ∑ j, s.mat χ u i j * s.E χ j q =
      s.E χ i q * u (s.color q.1.1.out,q.1.2) := by
  rcases q with ⟨⟨r,p⟩,_⟩
  change ∑ j, s.mat χ u i j * s.colFn χ j r.out p = s.colFn χ i r.out p * u (s.color r.out,p)
  rw [s.vec χ u (fun j => s.colFn χ j r.out p)]
  have w z : χ (-z) p = χ p z := by rw [χ.neg_left, hp.swap p z]
  simp only [s.col_go, w, ← mul_assoc, ← sum_mul]
  rw [kern_inv hp]
  by_cases h : s.colFn χ i r.out p = 0
  · rw [h,mul_zero,zero_mul]
  · rw [(s.col_origin χ h).1,mul_comm]

/--
Non-free-action square diagonalization; no control asserted on
the indexing by colors (index labels permuted freely).
-/
public theorem diagonalize
    : ∃ d : L → B × G, ∃ M N : Matrix L L K,
      (∀ u, s.mat χ u * M = M * Matrix.diagonal (u ∘ d))
        ∧ M * N = (Fintype.card G : K) • (1 : Matrix L L K)
        ∧ N * M = (Fintype.card G : K) • (1 : Matrix L L K)
        ∧ ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∀ i j, v (M i j) ≤ 1 ∧ v (N i j) ≤ 1 := by
  let e := Fintype.equivOfCardEq (s.card_eq hp)
  refine ⟨
    fun i => (s.color (e i).1.1.out, (e i).1.2),
    .of (fun i j => s.E χ i (e j)),
    .of (fun i j => s.R χ (e i) j),
    ?_,
    ?_,
    ?_,
    ?_
  ⟩
  · intro u
    ext i j
    rw [Matrix.mul_diagonal]
    exact s.mult hp u i (e j)
  · ext i j
    rw [Matrix.mul_apply]
    have h := e.sum_comp (fun q => s.E χ i q * s.R χ q j)
    simp only [Matrix.of_apply, h, s.ER hp]
    simp [Matrix.one_apply]
  · ext i j
    simp [Matrix.mul_apply, s.RE hp, Matrix.one_apply]
  · intro v hv i j
    constructor
    · unfold Matrix.of E colFn
      change v (∑ z, _) ≤ _
      refine (hv.apply_sum_le_sup univ_nonempty).trans (sup'_le _ _ fun z _ => ?_)
      split <;> simp [abs_chi]
    · rw [Matrix.of_apply, R, coeff]
      split <;> simp [abs_chi]

end OAI.NumberTheory.RankCircuits.Spectral.Shift
