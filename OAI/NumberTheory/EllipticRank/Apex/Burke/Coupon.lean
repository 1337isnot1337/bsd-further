/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Flag

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Rules of availability (instantiate at center in `Gas.furnace`). -/
structure Fuel (A : Type) [CommRing A] where
  ok : ℝ → A → Prop
  zero a : ok a 0
  one : ok 0 1
  neg {a x} : ok a x → ok a (-x)
  add {a x y} : ok a x → ok a y → ok a (x + y)
  mul {a b x y} : ok a x → ok b y → ok (a + b) (x * y)

namespace Fuel

variable {A ι : Type} [CommRing A] (f : Fuel A)

lemma sum {a} (s : Finset ι) {x : ι → A} (h : ∀ i ∈ s, f.ok a (x i)) :
    f.ok a (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => f.add) (f.zero _) h

lemma prod (s : Finset ι) {a : ι → ℝ} {x : ι → A} (h : ∀ i ∈ s, f.ok (a i) (x i)) :
    f.ok (∑ i ∈ s, a i) (∏ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact f.one
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact f.mul (h i (by simp)) (ih (fun _ hj => h _ (by simp [hj])))

lemma pow {a} {x : A} (h : f.ok a x) (n : ℕ) : f.ok (a*n) (x^n) := by
  induction n with
  | zero => simpa using f.one
  | succ n ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact f.mul ih h

/-- Pay column scores; determinant gets sum. -/
lemma det [Fintype ι] [DecidableEq ι] (B : Matrix ι ι A) {a : ι → ℝ}
    (h : ∀ j i, f.ok (a i) (B j i)) : f.ok (∑ i, a i) B.det := by
  rw [Matrix.det_apply]
  refine f.sum _ fun p _ => ?_
  have term := f.prod Finset.univ (fun i _ => h (p i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
  · simpa [e]
  · simpa [e] using f.neg term

end Fuel

variable {σ : Type} [Fintype σ]
variable {K : Type} [CommRing K]

/-- Score on monomials induced by variable scores. -/
def linear (s : σ → ℝ) : (σ →₀ ℕ) →+ ℝ where
  toFun a := ∑ i, s i * a i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]

theorem linear_one (s : σ → ℝ) (i : σ) : linear s (Finsupp.single i 1) = s i := by
  simp [linear, Finsupp.single_apply]

open MvPolynomial

lemma Fuel.mon (f : Fuel (MvPolynomial σ K)) {s}
    (h : ∀ i, f.ok (s i) (X i)) (a : σ →₀ ℕ) :
    f.ok (linear s a) (monomial a 1) := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype _ _ (by simp)]
  exact f.prod Finset.univ (fun i _ => f.pow (h i) _)

namespace Flag

open Burke Route
variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

/-- A slot in column i can occur only in the term of the node over i. -/
private lemma path_at (s : F.Slot) (i : (F.c k).Col) (p : (F.c k).Col → Prop)
    (support : ∀ a, p a → ∃ j, r.y a j)
    (entry : ∀ a : r.Node,
      (xw k r a a + yw k r a a) s = if a.val = i ∧ p a then 1 else 0) :
    path k r s = if p i then 1 else 0 := by
  rw [path, tracks, Finsupp.finsetSum_apply]
  trans ∑ a, if a = i ∧ p a then 1 else 0
  · refine r.sum_nodes _ _ ?_ entry
    exact fun a ha => ite_eq_right fun h => ha (support a h.2)
  · simp [ite_and]

lemma path_at_y (i : (F.c k).Col) (j : (F.c k).Row) :
    path k r (F.y k j i) = if r.y i j then 1 else 0 := by
  apply path_at k r _ i (fun a => r.y a j) (fun _ h => ⟨j, h⟩)
  intro a
  have miss : xw k r a a (F.y k j i) = 0 := by
    unfold xw
    split <;> simp [Fleet.x, Fleet.y, Chunk.x, Chunk.y]
  rw [Finsupp.add_apply, miss, zero_add]
  simp [yw, Finsupp.single_apply, Fleet.y, Chunk.y, r.row_eq a, and_comm]

lemma path_at_x (i : (F.c k).Col) (j : (F.c k).Lane) :
    path k r (F.x k i j) = if r.x i j then 1 else 0 := by
  apply path_at k r _ i (fun a => r.x a j) (fun _ h => r.link h)
  intro a
  by_cases h : r.Mark a
  · simp [xw, yw, h, Finsupp.single_apply, Fleet.x, Fleet.y, Chunk.x, Chunk.y, lane_eq h]
  · have miss : ¬ r.x a j := fun hj => h ⟨j, hj⟩
    simp [xw, yw, h, Fleet.x, Fleet.y, Chunk.x, Chunk.y, miss]

lemma path_out (k' : F.I) (ne : k ≠ k') (s : (F.c k').Slot) :
    path k r ⟨k',s⟩ = 0 := by
  rw [path,tracks,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.add_apply,xw,yw]
  split <;> simp [Fleet.x,Fleet.y,ne]

theorem marks : r.marks = ∑ i, if r.Mark i then 1 else 0 := by
  unfold Route.marks
  symm
  refine r.sum_nodes _ _ ?_ ?_
  · intro i hi
    exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hi (r.link h)
  intro i
  by_cases h : r.Mark i
  · simp [h, lane_eq h]
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h ⟨j, e⟩).symm

/-- Score route determinant: linear plus bonus e per mark. -/
theorem coupon
    (f : Fuel (MvPolynomial F.Slot K)) (s : ℝ) (e : F.I → ℝ)
    (var : ∀ i, f.ok s (X i)) (out : ∀ j, f.ok (2 * s + e j.1) (F.quad K j))
    : f.ok (linear (fun _ => s) (path k r) + e k * r.marks) (mat k r K).det := by
  rw [path, tracks, map_sum, marks, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply f.det
  intro j i
  simp only [mat, Matrix.of_apply, map_add, yw, linear_one, xw]
  by_cases h : r.Mark i
  · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h, linear_one, Nat.cast_one, mul_one, ← two_mul]
    exact out ⟨k, _⟩
  · simpa [h] using var (F.y k (r.row j) i)

end Flag
end OAI.NumberTheory.EllipticRank.Apex
