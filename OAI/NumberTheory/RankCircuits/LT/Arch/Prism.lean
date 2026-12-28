/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Roll
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Elementary symmetric powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Prism

open Polynomial

abbrev Index (n : ℕ) := Fin (n + 1)
variable {n : ℕ}

def mono (i : Index n) (x y : ℂ) : ℂ := x ^ i.val * y ^ (n - i.val)

lemma mono_one (i : Index n) (x : ℂ) : mono i x 1 = x ^ i.val := by simp [mono]

lemma mono_scale (i : Index n) (z x y : ℂ) : mono i (z*x) (z*y) = z^n * mono i x y := by
  rw [mono,mono,mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,
    Nat.add_sub_of_le (show i.val ≤ n by omega)]

def coeffPoly (n j : ℕ) (a b c d : ℂ) : Polynomial ℂ :=
  (C a * X + C c) ^ j * (C b * X + C d) ^ (n - j)

def grid (i j : Index n) (a b c d : ℂ) : ℂ := (coeffPoly n j a b c d).coeff i

lemma coeffPoly_degree {j : ℕ} (h : j ≤ n) (a b c d : ℂ) :
    (coeffPoly n j a b c d).natDegree ≤ n := by
  unfold coeffPoly
  compute_degree!
  omega

lemma grid_eq (j : Index n) (x y a b c d : ℂ) :
    mono j (x*a+y*c) (x*b+y*d) = ∑ i, grid i j a b c d * mono i x y := by
  -- Homogenize the product of linear factors, then evaluate at `(x, y)`.
  have line (a c : ℂ) (k : ℕ) : ((C a * X + C c) ^ k).homogenize k =
      (.C a * .X 0 + .C c * .X 1) ^ k := by
    simpa using homogenize_finsetProd (s := Finset.range k) (p := fun _ => C a * X + C c)
      (n := fun _ => 1) (fun _ _ => natDegree_linear_le)
  have h := homogenize_mul ((C a * X + C c) ^ j.val) ((C b * X + C d) ^ (n - j.val))
    (m := j) (n := n - j) (by compute_degree!) (by compute_degree!)
  rw [line, line, Nat.add_sub_of_le (show j.val ≤ n by omega)] at h
  have e := congrArg (MvPolynomial.eval ![x, y]) h
  simpa [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    MvPolynomial.eval_monomial, Finset.sum_range, mono, grid, coeffPoly,
    mul_comm x, mul_comm y] using e.symm

lemma eq_of_powers {a b : Index n → ℂ}
    (h : ∀ t : ℝ, ∑ i, a i * (t:ℂ)^i.val = ∑ i, b i * (t:ℂ)^i.val)
    (i : Index n) : a i = b i := by
  let p (f : Index n → ℂ) := ∑ i, C (f i) * X^i.val
  have e : p a = p b := eq_of_infinite_eval_eq _ _
    ((infinite_range_of_injective Complex.ofReal_injective).mono (by
      rintro _ ⟨t,rfl⟩
      simpa [p,eval_finsetSum] using h t))
  simpa [p,coeff_C_mul,coeff_X_pow,Fin.val_inj] using congrArg (fun q => q.coeff i) e

lemma eq_of_pair_powers {a b : Index n × Index n → ℂ}
    (h : ∀ t : ℂ, ∑ i, a i * (t^i.1.val * conj t^i.2.val) =
      ∑ i, b i * (t^i.1.val * conj t^i.2.val))
    (i : Index n × Index n) : a i = b i := by
  let p (f : Index n × Index n → ℂ) u v := ∑ i, f i * (u^i.1.val * v^i.2.val)
  -- polarization: u=x0+t*y0,v=bar x0+t*bar y0 at t=i
  have e (u v : ℝ) : p a u v = p b u v := by
    let x : ℂ := (u+v)/2
    let y : ℂ := Complex.I * ((v-u)/2)
    let q (f : Index n × Index n → ℂ) :=
      ∑ i, C (f i) * ((C x + X * C y)^i.1.val *
        (C (conj x) + X * C (conj y))^i.2.val)
    have s : q a = q b := eq_of_infinite_eval_eq _ _
      ((infinite_range_of_injective Complex.ofReal_injective).mono (by
        rintro _ ⟨t,rfl⟩
        simpa [q,eval_finsetSum] using h (x+y*t)))
    have ex : x + y * Complex.I = u := by
      apply Complex.ext <;> simp [x,y]
      ring
    have ey : conj x + conj y * Complex.I = v := by
      apply Complex.ext <;> simp [x,y,map_ofNat]
      ring
    simpa [q,p,eval_finsetSum,ex,ey] using congrArg (eval Complex.I) s
  refine eq_of_powers (a := fun j => a (i.1,j)) (b := fun j => b (i.1,j)) (fun v => ?_) i.2
  refine eq_of_powers (a := fun m => ∑ j, a (m,j) * (v:ℂ)^j.val)
    (b := fun m => ∑ j, b (m,j) * (v:ℂ)^j.val) (fun u => ?_) i.1
  simp only [Finset.sum_mul]
  simpa only [p, Fintype.sum_prod_type, mul_assoc, mul_comm, mul_left_comm] using e u v

@[fun_prop] lemma grid_cont {T : Type*} [TopologicalSpace T] (i j : Index n)
    {a b c d : T → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => grid i j (a t) (b t) (c t) (d t)) := by
  have line {a c : T → ℂ} (ha : Continuous a) (hc : Continuous c) (k m : ℕ) :
      Continuous fun t => ((C (a t) * X + C (c t)) ^ k).coeff m := by
    simp only [add_pow, mul_pow, finsetSum_coeff, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_C_mul]
    fun_prop
  simp only [grid, coeffPoly, coeff_mul]
  exact continuous_finsetSum _ fun _ _ => (line ha hc _ _).mul (line hb hd _ _)

def cell (i j : Index n) (g : GL2 ℂ) := grid i j g.a g.b g.c g.d

@[fun_prop] lemma cell_cont (i j : Index n) : Continuous (cell i j) := by
  unfold cell; fun_prop

lemma cell_eq (j : Index n) (x g : GL2 ℂ) :
    mono j (x*g).c (x*g).d = ∑ i, cell i j g * mono i x.c x.d := by
  rw [mul_c,mul_d]; exact grid_eq ..

lemma cell_mul (i j : Index n) (g h : GL2 ℂ) :
    cell i j (g*h) = ∑ k, cell i k g * cell k j h := by
  refine eq_of_powers (a := fun i => cell i j (g*h))
    (b := fun i => ∑ k, cell i k g * cell k j h) (fun t => ?_) i
  have e := congrArg (fun m : GL2 ℂ => mono j m.c m.d)
    (mul_assoc (lower (t:ℂ)) g h).symm
  rw [cell_eq, cell_eq] at e
  simp only [cell_eq, lower_c, lower_d, mono_one, Finset.mul_sum] at e
  rw [e, Finset.sum_comm]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Prism
end Arch
end OAI.NumberTheory.RankCircuits.LT
