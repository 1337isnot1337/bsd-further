/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.DiffOp
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Mixed derivatives and forward differences

`mixed_eq_iff_diff` compares the two operators on a forward-stable set
when the prescribed value is invariant under the listed translations.
`p.Along v` means affinity along `v`, i.e. second derivative zero.
A single second-difference equation for all basepoints already suffices.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul.Poly

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affinity along v. -/
@[expose]
def Along (p : Poly E) (v : E) : Prop := d v ^ 2 • p = 0

variable {p q : Poly E} {v : E}

namespace Along

theorem sq (h : p.Along v) : d v ^ 2 • p = 0 := h

theorem zero : (0 : Poly E).Along v := smul_zero _

theorem add (hp : p.Along v) (hq : q.Along v) : (p + q).Along v := by
  rw [Along, smul_add, hp.sq, hq.sq, add_zero]

theorem smul (hp : p.Along v) (r : ℝ) : (r • p).Along v := by
  rw [Along, smul_comm, hp.sq, smul_zero]

theorem op (hp : p.Along v) (A : DiffOp E) : (A • p).Along v := by
  rw [Along, smul_comm, hp.sq, smul_zero]

theorem smul_dir (hp : p.Along v) (r : ℝ) : p.Along (r • v) := by
  rw [Along, map_smul, smul_pow, smul_assoc, hp.sq, smul_zero]

theorem aff {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) (x : E) : (aff L x p).Along w := by
  rw [Along, smul_aff, map_pow, DiffOp.push_d, hp.sq, map_zero]

theorem comp {L : F →L[ℝ] E} {w : F} (hp : p.Along (L w)) : (comp L p).Along w := by
  rw [comp_eq_aff]
  exact hp.aff _

end Along

open Polynomial

theorem derivative_line (p : Poly E) (x v : E) : derivative (line x v p) = line x v (d v • p) := by
  induction p using Poly.induction with
  | algebraMap r => rw [line_const, derivative_C, d_const, map_zero]
  | lin L =>
    rw [line_lin, d_lin, line_const, map_add, derivative_C, derivative_mul, derivative_X,
      derivative_C, mul_zero, add_zero, one_mul, zero_add]
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | mul p q hp hq => simp only [map_add, map_mul, derivative_mul, d_mul, hp, hq]

theorem line_eq_const (h : d v • p = 0) (x : E) : line x v p = C (p x) := by
  rw [eq_C_of_derivative_eq_zero (p := line x v p) (by rw [derivative_line, h, map_zero]),
    coeff_zero_line]

theorem eval_add_of_d_zero (h : d v • p = 0) (x : E) : p (x + v) = p x := by
  simpa using congrArg (eval (1 : ℝ)) (line_eq_const h x)

private theorem line_eq_of_derivative {x : E} {c : ℝ} (h : line x v (d v • p) = C c) :
    line x v p = C (p x) + X * C c := by
  rw [← sub_eq_iff_eq_add]
  have hd : derivative (line x v p - X * C c) = 0 := by
    rw [map_sub, derivative_line, h, derivative_mul, derivative_X, derivative_C,
      one_mul, mul_zero, add_zero, sub_self]
  rw [eq_C_of_derivative_eq_zero hd, coeff_sub, coeff_zero_line, coeff_mul_C]
  simp

theorem Along.line_eq (h : p.Along v) (x : E) : line x v p = C (p x) + X * C ((d v • p) x) := by
  have h' : d v • (d v • p) = 0 := by
    rw [← mul_smul, ← pow_two, h.sq]
  exact line_eq_of_derivative (line_eq_const h' x)

theorem Along.eval_add_smul (h : p.Along v) (x : E) (t : ℝ)
    : p (x + t • v) = p x + t * (d v • p) x := by
  rw [← eval_line, h.line_eq, eval_add, eval_mul, eval_X, eval_C, eval_C]

theorem Along.eval_add (h : p.Along v) (x : E) : p (x + v) = p x + (d v • p) x := by
  simpa using h.eval_add_smul x 1

theorem Along.d_eval (h : p.Along v) (x : E) : (d v • p) x = p (x + v) - p x := by
  rw [h.eval_add, add_sub_cancel_left]

/-- On each forward progression the prescribed slope stays fixed. Natural samples
determine either the derivative of the line polynomial or the polynomial itself. -/
theorem d_eq_iff_diff {D : Set E} (v : E) (p : Poly E) (g : E → ℝ)
    (hs : ∀ x ∈ D, x + v ∈ D) (hg : ∀ x ∈ D, g (x + v) = g x) :
    (∀ x ∈ D, (d v • p) x = g x) ↔ ∀ x ∈ D, (shift v p - p) x = g x := by
  have samples (x : E) (hx : x ∈ D) (n : ℕ) :
      x + (n : ℝ) • v ∈ D ∧ g (x + (n : ℝ) • v) = g x := by
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      exact ⟨hs _ ih.1, (hg _ ih.1).trans ih.2⟩
  constructor
  · intro h x hx
    have slope : line x v (d v • p) = C (g x) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
      rintro _ ⟨n, rfl⟩
      obtain ⟨hn, hn'⟩ := samples x hx n
      rw [Set.mem_ofPred_eq, eval_line, eval_C, h _ hn, hn']
    have step := congrArg (eval (1 : ℝ)) (line_eq_of_derivative slope)
    rw [sub_apply, shift_apply, sub_eq_iff_eq_add']
    simpa using step
  · intro h x hx
    have affine : line x v p = C (p x) + X * C (g x) := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
      rintro _ ⟨n, rfl⟩
      rw [Set.mem_ofPred_eq, eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C]
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨hn, hn'⟩ := samples x hx n
        have step := h _ hn
        rw [sub_apply, shift_apply, hn', sub_eq_iff_eq_add'] at step
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, step, ih, add_mul, one_mul, add_assoc]
    rw [← coeff_one_line, affine, coeff_add, coeff_mul_C]
    simp

/-- A translation-invariant target gives equivalent mixed derivative and forward
difference equations. Directions may repeat and only forward steps must stay in `D`. -/
theorem mixed_eq_iff_diff {D : Set E} (vs : List E) (p : Poly E) (g : E → ℝ)
    (hs : ∀ v ∈ vs, ∀ x ∈ D, x + v ∈ D)
    (hg : ∀ v ∈ vs, ∀ x ∈ D, g (x + v) = g x) :
    (∀ x ∈ D, ((vs.map d).prod • p) x = g x) ↔
      ∀ x ∈ D, (vs.foldl (fun q v => shift v q - q) p) x = g x := by
  induction vs generalizing p with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, List.foldl_cons]
    rw [d_eq_iff_diff v _ g (hs v List.mem_cons_self) (hg v List.mem_cons_self)]
    rw [← smul_shift, ← smul_sub]
    exact ih _ (fun w hw => hs w (List.mem_cons_of_mem _ hw))
      (fun w hw => hg w (List.mem_cons_of_mem _ hw))

/-- The constant mixed derivative equation in two directions is a four-point identity. -/
theorem mixed_pair_eq_iff_diff {D : Set E} (p : Poly E) (u v : E) (c : ℝ)
    (hu : ∀ x ∈ D, x + u ∈ D) (hv : ∀ x ∈ D, x + v ∈ D) :
    (∀ x ∈ D, ((d u * d v) • p) x = c) ↔
      ∀ x ∈ D, p (x + u + v) - p (x + u) - (p (x + v) - p x) = c := by
  have hs : ∀ w ∈ [v, u], ∀ x ∈ D, x + w ∈ D := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl)
    · exact hv
    · exact hu
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    mul_comm (d v) (d u), List.foldl_cons, List.foldl_nil, sub_apply, shift_apply] using
    mixed_eq_iff_diff [v, u] p (fun _ => c) hs (fun _ _ _ _ => rfl)

theorem d_eq_zero_iff : d v • p = 0 ↔ ∀ x, p (x + v) = p x := by
  simpa [DFunLike.ext_iff, sub_eq_zero] using
    d_eq_iff_diff (D := Set.univ) v p (fun _ => 0) (by simp) (by simp)

/-- Affinity already follows from a single second-difference equation. -/
theorem along_iff : p.Along v ↔ ∀ x, p (x + v + v) - p (x + v) = p (x + v) - p x := by
  simpa [Along, pow_two, DFunLike.ext_iff, sub_eq_zero] using
    mixed_pair_eq_iff_diff (D := Set.univ) p v v 0 (by simp) (by simp)

theorem isClosed_along (p : Poly E) : IsClosed {v | p.Along v} := by
  simp_rw [along_iff]
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)

theorem Along.d_nonneg (h : p.Along v) {x : E} (hh : ∀ t : ℝ, 0 ≤ t → 0 ≤ p (x + t • v))
    : 0 ≤ (d v • p) x := by
  by_contra! hd
  have hz : 0 ≤ p x := by simpa using hh 0 le_rfl
  have ht : 0 ≤ -(p x + 1) / (d v • p) x :=
    div_nonneg_of_nonpos (neg_nonpos.mpr (add_nonneg hz zero_le_one)) hd.le
  have := hh _ ht
  rw [h.eval_add_smul, div_mul_cancel₀ _ hd.ne, neg_add_rev, add_left_comm, add_neg_cancel,
      add_zero, Left.nonneg_neg_iff]
    at this
  exact not_le_of_gt zero_lt_one this

theorem Along.d_zero_of_nonneg (h : p.Along v) {x : E} (hh : ∀ t : ℝ, 0 ≤ p (x + t • v))
    : (d v • p) x = 0 := by
  suffices h' : 0 ≤ (d ((-1 : ℝ) • v) • p) x from
    le_antisymm (by simpa using h') (h.d_nonneg fun t _ => hh t)
  apply (h.smul_dir _).d_nonneg
  intro t _
  rw [← mul_smul]
  exact hh _

end OAI.NumberTheory.BSD.RADCOM.Eul.Poly
