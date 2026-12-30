/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Badge
public import OAI.NumberTheory.EllipticRank.Apex.Lead
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial Matrix

open Burke Route

namespace Fleet

def priority (F : Fleet) : F.Slot → ℤ
  | ⟨_, .inl (i, j)⟩ => cx i j
  | ⟨_, .inr (k, i)⟩ => cy k i

/-- Monomial weight shared by all routes. -/
def weight (F : Fleet) : Weight F.Slot :=
  Finsupp.liftAddHom (fun s => ⟨⟨fun n => n * F.priority s, by simp⟩, fun _ _ => by simp [add_mul]⟩)

lemma weight_one {F : Fleet} (s : F.Slot) :
    F.weight (Finsupp.single s 1) = F.priority s := by simp [weight]

variable (F : Fleet)
variable (K : Type) [CommRing K]

/-- Entry polynomial in slot variables. -/
def quad (e : F.Entry) : MvPolynomial F.Slot K := ∑ i, X (F.x e.1 i e.2.2) * X (F.y e.1 e.2.1 i)

end Fleet

namespace Flag

variable {F : Fleet} (k : F.I) (r : Route (F.c k).l (F.c k).m (F.c k).n)

def xw (i : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ :=
  if h : r.Mark i then Finsupp.single (F.x k a (lane h)) 1 else 0

def yw (j : r.Node) (a : (F.c k).Col) : F.Slot →₀ ℕ := Finsupp.single (F.y k (r.row j) a) 1

/-- Exponents in determinant term. -/
def tracks (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :=
  ∑ i, (xw k r i (f i) + yw k r (p i) (f i))

theorem charge (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node)
    : F.weight (tracks k r f p) = r.charge f p := by
  rw [tracks, map_sum, Route.charge]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_add, yw, Fleet.weight_one]
  congr 1
  rw [xw, cx']
  split
  · rw [Fleet.weight_one]; rfl
  · rw [map_zero]

/-- Route monomial exponents; see `path_at_x`, `path_at_y`. -/
def path := tracks k r Subtype.val 1

variable (K : Type) [CommRing K]

/-- Use columns of Y, except columns of YX for marks. -/
def mat : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i =>
    if h : r.Mark i then
      F.quad K ⟨k, r.row j, lane h⟩
    else
      X (F.y k (r.row j) i)

/-- Only a marked column expands over all inner indices. -/
def choices (i : r.Node) : Finset (F.c k).Col :=
  if r.Mark i then Finset.univ else {i.val}

/-- Select one term per column from the expansion on Y. -/
def sel (f : r.Node → (F.c k).Col) : Matrix r.Node r.Node (MvPolynomial F.Slot K) :=
  of fun j i => monomial (xw k r i (f i)) 1 * X (F.y k (r.row j) (f i))

theorem det_sum :
    (mat k r K).det = ∑ f ∈ Fintype.piFinset (choices k r), (sel k r K f).det := by
  have mult j i : mat k r K j i = ∑ a ∈ choices k r i,
      monomial (xw k r i a) 1 * X (F.y k (r.row j) a) := by
    by_cases h : r.Mark i
    · simp [mat, choices, xw, h, Fleet.quad, X]
    · simp [mat, choices, xw, h]
  simp_rw [det_apply', mult, Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

/-- After factoring out the X monomials, a repeated Y column kills the determinant. -/
theorem det_zero {f : r.Node → (F.c k).Col} (h : ¬ Function.Injective f) :
    (sel k r K f).det = 0 := by
  obtain ⟨i, j, e, ne⟩ := Function.not_injective_iff.mp h
  refine (Matrix.det_mul_row
    (fun i => monomial (xw k r i (f i)) 1)
    (of fun j i => X (F.y k (r.row j) (f i)))).trans ?_
  exact mul_eq_zero_of_right _ (det_zero_of_column_eq ne fun _ => by simp [e])

theorem term_eq (f : r.Node → (F.c k).Col) (p : Equiv.Perm r.Node) :
    ∏ i, sel k r K f (p i) i = monomial (tracks k r f p) 1 := by
  rw [tracks, monomial_sum_one]
  simp only [sel, of_apply, X, yw, monomial_mul_monomial, one_mul]

theorem coeff_edge (b : F.Slot →₀ ℕ) (low : F.weight b ≤ F.weight (path k r))
    : (mat k r K).det.coeff b = (monomial (path k r) 1).coeff b := by
  -- Discard repeated columns before expanding each determinant.
  have keep (f) (_ : f ∈ Fintype.piFinset (choices k r))
      (hne : (sel k r K f).det ≠ 0) : Function.Injective f :=
    by_contra fun h => hne (det_zero k r K h)
  rw [det_sum, ← Finset.sum_filter_of_ne keep]
  -- Priority singles out the pair (diagonal assignment, identity permutation).
  simp_rw [det_apply, term_eq]
  have diag : Subtype.val ∈ Fintype.piFinset (choices k r) := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases h : r.Mark i
    · simp [choices, h]
    · simp [choices, h]
  rw [← Finset.sum_product', coeff_sum]
  rw [Finset.sum_eq_single_of_mem (Subtype.val, 1) (Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨diag, Subtype.val_injective⟩, Finset.mem_univ _⟩)]
  · simp only [map_one, one_smul, path]
  rintro ⟨f, p⟩ mem ne
  obtain ⟨allowed, inj⟩ := Finset.mem_filter.mp (Finset.mem_product.mp mem).1
  have rule (i) (h : ¬ r.Mark i) : f i = i := by
    simpa [choices, h] using Fintype.mem_piFinset.mp allowed i
  have off : tracks k r f p ≠ b := by
    rintro rfl
    rw [charge, path, charge] at low
    exact ne (Prod.ext_iff.mpr (r.priority f p inj rule low))
  rw [coeff_smul, coeff_monomial, ite_eq_right off, smul_zero]

/-- Route determinant leads with the route monomial (`priority`). -/
theorem lead : Lead F.weight (mat k r K).det (path k r) where
  one := (coeff_edge k r K _ le_rfl).trans (by simp [coeff_monomial])
  vanish b ne low := (coeff_edge k r K b low).trans (by simp [coeff_monomial, ne.symm])

end Flag
end OAI.NumberTheory.EllipticRank.Apex
