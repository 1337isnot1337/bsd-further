/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Mono
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Affine
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.ChartDense
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-!
# Monomial basis of sections of n θ

Restrict a section to the finite chart and write as a polynomial. Clearing to
a sufficiently high twist gives a global identity by schematic density.
Evaluation at the origin then shows that no pole above n can occur.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable {E : Curve} {A : Type} [CommRing A] {n : ℕ}

namespace Coord

/-- Coefficient at pole index p ≠ 1. -/
def coeff (p : ℕ) : E.Coord A →ₗ[A] A :=
  (Polynomial.lcoeff A (xp p)).comp
    ((if yp p = 0 then QuadraticAlgebra.reₗ _ _ else QuadraticAlgebra.imₗ _ _).restrictScalars A)

theorem coeff_even (i : ℕ) (a : E.Coord A) : coeff (2 * i) a = a.re.coeff i := by
  simp only [coeff, xp_even, yp_even, ite_true]
  rfl

theorem coeff_odd (i : ℕ) (a : E.Coord A) : coeff (2 * i + 3) a = a.im.coeff i := by
  simp only [coeff, xp_odd, yp_odd, one_ne_zero, ite_false]
  rfl

theorem coeff_ext {a b : E.Coord A} (h : ∀ p, p ≠ 1 → coeff p a = coeff p b) : a = b := by
  apply QuadraticAlgebra.ext <;> apply Polynomial.ext <;> intro i
  · rw [← coeff_even, ← coeff_even, h _ (by omega)]
  · rw [← coeff_odd, ← coeff_odd, h _ (by omega)]

def Bounded (a : E.Coord A) (n : ℕ) : Prop := ∀ p, p ≠ 1 → n < p → coeff p a = 0

theorem exists_bound (a : E.Coord A) (k : ℕ) : ∃ n ≥ k, a.Bounded n := by
  refine ⟨k + 2 * a.re.natDegree + 2 * a.im.natDegree + 3, by omega, fun p hp => ?_⟩
  refine pole_induction (motive := fun p => _ < p → coeff p a = 0) ?_ ?_ p hp
  · intro i hi
    rw [coeff_even]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro i hi
    rw [coeff_odd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

def monomial (E : Curve) (A : Type) [CommRing A] (p : ℕ) : E.Coord A :=
  E.coordX A ^ xp p * E.coordY A ^ yp p

theorem coeff_monomial {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1)
    : coeff p (monomial E A q) = if p = q then 1 else 0 := by
  have me (i) : monomial E A (2 * i) = Double.incl _ (Polynomial.X ^ i) := by
    rw [monomial, xp_even, yp_even, pow_zero, mul_one, map_pow]
    rfl
  have mo (i) : monomial E A (2 * i + 3) = Double.incl _ (Polynomial.X ^ i) * Double.gen _ := by
    rw [monomial, xp_odd, yp_odd, pow_one, map_pow]
    rfl
  refine pole_induction ?_ ?_ p hp <;> intro i <;> refine pole_induction ?_ ?_ q hq <;> intro j
  · rw [coeff_even, me, Double.re_incl, Polynomial.coeff_X_pow]
    simp
  · rw [coeff_even, mo, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, me, ite_eq_right (by omega)]; simp [-map_pow]
  · rw [coeff_odd, mo]
    simp [-map_pow, Polynomial.coeff_X_pow]

/-- Extract one coefficient from a linear combination of the chart monomials. -/
theorem coeff_sum_monomial (c : Pole n → A) (p : Pole n)
    : coeff p (∑ q : Pole n, c q • monomial E A q) = c p := by
  have hm (q : Pole n) : coeff p (monomial E A q) = if p = q then 1 else 0 := by
    simp only [coeff_monomial p.ne_one q.ne_one, Pole.ext_iff]
  simp [hm]

theorem monomial_linearIndependent (E : Curve) (A : Type) [CommRing A] (n : ℕ)
    : LinearIndependent A (fun p : Pole n => monomial E A p) := by
  rw [Fintype.linearIndependent_iff]
  intro c h p
  rw [← coeff_sum_monomial (E := E) c p, h, map_zero]

theorem expansion {a : E.Coord A} (h : a.Bounded n)
    : a = ∑ p : Pole n, coeff p a • monomial E A p := by
  apply coeff_ext
  intro k hk
  by_cases he : k ≤ n
  · exact (coeff_sum_monomial (fun p : Pole n => coeff p a) ⟨k, hk, he⟩).symm
  rw [h k hk (lt_of_not_ge he), map_sum]
  symm
  apply Finset.sum_eq_zero
  intro p _
  have hne : k ≠ p.val := fun e => he (e ▸ p.le)
  rw [map_smul, coeff_monomial hk p.ne_one, ite_eq_right hne, smul_zero]

theorem monomial_eq (E : Curve) (A : Type) [CommRing A] (p : ℕ)
    : monomial E A p = E.coordX A ^ xp p * E.coordY A ^ yp p := by
  unfold monomial; exact Eq.refl _

end Coord

variable (E A)

@[expose]
def monoSect (p : Pole n) : (n • E.theta A).sects := ⟨E.mono A p, E.mono_mem A p⟩

private def chartRes (n : ℕ) : (n • E.theta A).sects →ₗ[A] (Spec A (E.Coord A)).Reg where
  toFun s :=
    ⟨(E.chart A).comap s.val, by simpa using (n • E.theta A).comap_mem (E.chart A) s.property⟩
  map_add' s t := Subtype.ext (map_add (E.chart A).comap s.val t.val)
  map_smul' r s := Subtype.ext (map_smul (E.chart A).comap r s.val)

/-- Restriction to the finite chart. -/
def asPoly (n : ℕ) : (n • E.theta A).sects →ₗ[A] E.Coord A :=
  (Spec.regEquiv A _).symm.toLinearMap.comp (E.chartRes A n)

theorem coord_asPoly (s : (n • E.theta A).sects)
    : Spec.coord A _ (E.asPoly A n s) = (E.chart A).comap s.val :=
  congrArg Subtype.val ((Spec.regEquiv A _).apply_symm_apply (E.chartRes A n s))

theorem asPoly_injective (n : ℕ) : Function.Injective (E.asPoly A n) := by
  intro s t h
  apply Subtype.ext
  apply eq_of_chart s.property t.property
  rw [← coord_asPoly, ← coord_asPoly, h]

theorem asPoly_mono (p : Pole n) : E.asPoly A n (E.monoSect A p) = Coord.monomial E A p := by
  apply Spec.coord_injective A
  rw [coord_asPoly]
  apply Fn.ext
  intro R f
  simp [monoSect, mono_apply, Coord.monomial]

theorem expansion_of_bounded (s : (n • E.theta A).sects) (hs : (E.asPoly A n s).Bounded n)
    : s = ∑ p : Pole n, Coord.coeff p (E.asPoly A n s) • E.monoSect A p := by
  apply E.asPoly_injective
  simpa only [map_sum, map_smul, asPoly_mono] using Coord.expansion hs

private theorem top_coeff_zero
    (hn : n ≠ 1)
    (s : (n • E.theta A).sects)
    (hs : (E.asPoly A n s).Bounded n) (hz : ∀ R : LR A, s.val (R := R) 0 = 0)
    : Coord.coeff n (E.asPoly A n s) = 0 := by
  let a : Pole n → A := fun p => Coord.coeff p (E.asPoly A n s)
  change a (Pole.top hn) = 0
  apply Spec.coord_injective A
  apply Fn.ext
  intro R f
  rw [Spec.coord_apply, Spec.coord_apply, map_zero]
  have e : ∀ r, f r = algebraMap A R r := fun r => f.commutes r
  rw [e]
  have he : s.val = ∑ p : Pole n, a p • E.mono A p := by
    calc
      _ = (∑ p : Pole n, a p • E.monoSect A p).val :=
        congrArg Subtype.val (E.expansion_of_bounded A s hs)
      _ = _ := by rw [Submodule.coe_sum]; rfl
  specialize hz R
  rw [he] at hz
  simp only [Fn.sum_apply, Fn.smul_apply, mono_origin] at hz
  rw [Finset.sum_eq_single (Pole.top hn)] at hz
  · simpa [Algebra.smul_def] using hz
  · intro p _ hp
    rw [ite_eq_right (fun e : p.val = n => hp (Pole.ext e)), smul_zero]
  · simp

theorem asPoly_bounded (s : (n • E.theta A).sects) : (E.asPoly A n s).Bounded n := by
  classical
  let a := E.asPoly A n s
  let m := Nat.find (a.exists_bound n)
  obtain ⟨hle, hb⟩ : n ≤ m ∧ a.Bounded m := Nat.find_spec (a.exists_bound n)
  rcases hle.eq_or_lt with e | hlt
  · exact (congrArg a.Bounded e).mpr hb
  let t : (m • E.theta A).sects := ⟨
    s.val * E.sz A ^ (m - n),
    by
      have h := Line.mul_mem s.property (Line.pow_mem (E.sz_mem A) (m - n))
      rw [← add_nsmul, Nat.add_sub_of_le hle] at h
      exact h
  ⟩
  have ht : E.asPoly A m t = a := by
    apply Spec.coord_injective A
    rw [coord_asPoly, show Spec.coord A _ a = _ from E.coord_asPoly A s]
    ext
    simp [t]
  have hz (R : LR A) : t.val (R := R) 0 = 0 := by simp [t, show m - n ≠ 0 by omega]
  have hm (hne : m ≠ 1) : Coord.coeff m a = 0 := by
    rw [← ht]
    exact E.top_coeff_zero A hne t (ht.symm ▸ hb) hz
  exfalso
  apply Nat.find_min (a.exists_bound n) (show m - 1 < m by omega)
  refine ⟨by omega, fun p hp h => ?_⟩
  by_cases e : p = m
  · subst p; exact hm hp
  · exact hb p hp (by omega)

theorem monoSect_linearIndependent (n : ℕ) : LinearIndependent A (E.monoSect A (n := n)) := by
  apply LinearIndependent.of_comp (E.asPoly A n)
  simpa only [Function.comp_def, asPoly_mono] using Coord.monomial_linearIndependent E A n

theorem monoSect_span (n : ℕ) : ⊤ ≤ Submodule.span A (Set.range (E.monoSect A (n := n))) := by
  intro s _
  rw [E.expansion_of_bounded A s (E.asPoly_bounded A s)]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

/-- Basis indexed by possible pole orders. -/
def monoBasis (n : ℕ) : Module.Basis (Pole n) A (n • E.theta A).sects :=
  Module.Basis.mk (E.monoSect_linearIndependent A n) (E.monoSect_span A n)

theorem monoBasis_apply (p : Pole n) : E.monoBasis A n p = E.monoSect A p :=
  Module.Basis.mk_apply ..

@[simp]
theorem monoBasis_val (p : Pole n) : (E.monoBasis A n p).val = E.mono A p := by
  rw [monoBasis_apply]; rfl

theorem mono_expansion {s : (E.X A).Fn} (h : s ∈ (n • E.theta A).sects)
    : ∃ c : Pole n → A, s = ∑ p, c p • E.mono A p := by
  let t : (n • E.theta A).sects := ⟨s, h⟩
  refine ⟨
    fun p => Coord.coeff p (E.asPoly A n t),
    (congrArg Subtype.val (E.expansion_of_bounded A t (E.asPoly_bounded A t))).trans ?_
  ⟩
  rw [Submodule.coe_sum]
  rfl

theorem mono_linearIndependent (n : ℕ) : LinearIndependent A (E.mono A (n := n)) := by
  let S := (n • E.theta A).sects.restrictScalars A
  exact (E.monoSect_linearIndependent A n).map' S.subtype S.ker_subtype

theorem reg_scalar {s : (E.X A).Fn} (h : s ∈ (E.X A).Reg) : ∃ a : A, s = algebraMap A _ a := by
  have h0 : s ∈ (0 • E.theta A).sects := by simpa using h
  obtain ⟨c, rfl⟩ := E.mono_expansion A h0
  refine ⟨c 0, ?_⟩
  rw [Finset.sum_eq_single 0]
  · rw [mono_zero, pow_zero, Algebra.smul_def, mul_one]
  · intro p _ hp
    exact (hp (Pole.ext (Nat.eq_zero_of_le_zero p.le))).elim
  · simp

end OAI.NumberTheory.BSD.RADCOM.Curve
