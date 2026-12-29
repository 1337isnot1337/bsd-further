/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import OAI.NumberTheory.Amortize

/-!
# Means on arbitrary sets

We use expectations on bounded real-valued functions and
separation by Riesz extension. Adopt the convenience of total
linearity: values outside the bounded functions are synthetic,
carrying no positivity guarantees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Mean

variable {I J : Type*}

def Bounded (f : I → ℝ) : Prop := ∃ C : ℝ, ∀ i, |f i| ≤ C

namespace Bounded

variable {f g : I → ℝ}

lemma const (c : ℝ) : Bounded (fun _ : I => c) := ⟨_, fun _ => le_rfl⟩

lemma comp (h : Bounded f) (m : J → I) : Bounded (fun j => f (m j)) :=
  h.imp fun _ h _ => h _

lemma add (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i + g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  exact ⟨_, fun i => (abs_add_le ..).trans (add_le_add (hf i) (hg i))⟩

lemma neg (h : Bounded f) : Bounded (fun i => -f i) := by
  simpa [Bounded]

lemma sub (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i * g i) := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨C*D, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

lemma const_mul (h : Bounded f) (c : ℝ) : Bounded (fun i => c * f i) :=
  (const c).mul h

lemma sum {F : J → I → ℝ} {s : Finset J} (h : ∀ j ∈ s, Bounded (F j)) :
    Bounded (fun i => ∑ j ∈ s, F j i) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => .add) (const 0) h

lemma sandwich {u : I → ℝ} (hf : Bounded f) (hg : Bounded g)
    (h : ∀ i, f i ≤ u i) (k : ∀ i, u i ≤ g i) :
    Bounded u := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨D,hg⟩ := hg
  refine ⟨max C D, fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le_neg (le_max_left ..)).trans ((abs_le.mp (hf i)).1.trans (h i))
  · exact (k i).trans ((abs_le.mp (hg i)).2.trans (le_max_right ..))

end Bounded
end Mean

structure Mean (I : Type*) where
  avg : (I → ℝ) → ℝ
  const (c : ℝ) : avg (fun _ => c) = c
  add (f g : I → ℝ) : avg (fun i => f i + g i) = avg f + avg g
  const_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f
  mono {f g} (hf : Mean.Bounded f) (hg : Mean.Bounded g) (h : ∀ i, f i ≤ g i) : avg f ≤ avg g

namespace Mean

attribute [simp] const add const_mul

variable {I J : Type*} (E : Mean I)

include E in
lemma nonempty : Nonempty I :=
  (isEmpty_or_nonempty I).resolve_left fun _ =>
    zero_ne_one ((E.const 0).symm.trans ((congrArg E.avg (Subsingleton.elim ..)).trans (E.const 1)))

@[simp] lemma neg (f : I → ℝ) : E.avg (fun i => -f i) = -E.avg f := by
  simpa using E.const_mul (-1) f

@[simp] lemma sub (f g : I → ℝ) : E.avg (fun i => f i - g i) = E.avg f - E.avg g := by
  simp [sub_eq_add_neg]

@[simp] lemma mul_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i * c) = E.avg f * c := by
  simp [mul_comm _ c]

@[simp] lemma div_const (f : I → ℝ) (c : ℝ) : E.avg (fun i => f i / c) = E.avg f / c := by
  simp [div_eq_mul_inv]

@[simp] lemma sum (s : Finset J) (F : J → I → ℝ) :
    E.avg (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, E.avg (F j) := by
  rw [← Finset.sum_fn]
  exact map_sum (AddMonoidHom.mk' E.avg E.add) F s

lemma le_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, f i ≤ c) :
    E.avg f ≤ c :=
  (E.mono hf (.const c) h).trans_eq (E.const c)

lemma ge_const {f : I → ℝ} {c : ℝ} (hf : Bounded f) (h : ∀ i, c ≤ f i) :
    c ≤ E.avg f :=
  (E.const c).symm.trans_le (E.mono (.const c) hf h)

def map (m : I → J) : Mean J where
  avg f := E.avg fun i => f (m i)
  const c := E.const c
  add _ _ := E.add _ _
  const_mul _ _ := E.const_mul _ _
  mono hf hg h := E.mono (hf.comp m) (hg.comp m) fun _ => h _

lemma map_avg (m : I → J) (f : J → ℝ) :
    (E.map m).avg f = E.avg (fun i => f (m i)) := rfl

/--
Suppose the tests contain zero and are closed under addition.
If every constant upper bound of a test is nonnegative, there is a mean
whose value on every bounded test is nonnegative.
-/
theorem exists_by_tests
    (Test : (I → ℝ) → Prop) (h0 : Test 0) (hadd : ∀ f g, Test f → Test g → Test (f + g))
    (hsup : ∀ f, Test f → ∀ b : ℝ, (∀ i, f i ≤ b) → 0 ≤ b)
    : ∃ E : Mean I, ∀ f, Test f → Bounded f → 0 ≤ E.avg f := by
  obtain ⟨i⟩ : Nonempty I :=
    (isEmpty_or_nonempty I).resolve_left fun _ => by
      linarith only [hsup 0 h0 (-1) fun i => isEmptyElim i]
  let B : Submodule ℝ (I → ℝ) := {
    carrier := {f | Bounded f}
    zero_mem' := .const 0
    add_mem' := Bounded.add
    smul_mem' := fun c _ h => Bounded.const_mul h c
  }
  -- Restrict evaluation to the range of the constant-function map.
  let constants : ℝ →ₗ[ℝ] B := LinearMap.const.codRestrict B Bounded.const
  let eval : B →ₗ[ℝ] ℝ := (LinearMap.proj i).comp B.subtype
  let p := eval.toPMap constants.range
  let tests : AddSubmonoid (I → ℝ) := {
    carrier := {f | Test f}
    zero_mem' := h0
    add_mem' := fun {f g} => hadd f g
  }

  -- The generators include every bounded test and every bounded nonnegative function.
  let C := PointedCone.hull ℝ {x : B | ∃ f ∈ tests, f ≤ x.val}

  -- Rounding down costs at most the absolute bound on the majorant z.
  have round_le {r y z c : ℝ} (hr : 0 ≤ r) (hy : y ≤ z) (hz : |z| ≤ c) :
      (⌊r⌋₊ : ℝ) * y ≤ r * z + c := by
    refine (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans ?_
    rw [add_comm, ← sub_le_iff_le_add, ← sub_mul]
    apply le_of_abs_le
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Nat.abs_floor_sub_le hr)).trans hz

  -- Write a constant in the cone as a finite sum of generators with coefficients aᵢ.
  -- At scale n take ⌊n * aᵢ⌋₊ copies of the test below each generator.
  -- The sum of the generators' absolute bounds controls the loss independently of n.
  have nonneg (x : p.domain) (hx : x.val ∈ C) : 0 ≤ p x := by
    obtain ⟨_, b, rfl⟩ := x
    obtain ⟨k, a, u, hu⟩ := Submodule.mem_span_set'.mp hx
    let g (i : Fin k) := (u i).val.val
    have expansion (j : I) : ∑ i, (a i).val * g i j = b := by
      simpa only [Submodule.coe_sum, Finset.sum_apply] using!
        congrArg (fun y : B => y.val j) hu
    choose f hf hfg using fun i => show ∃ f ∈ tests, f ≤ g i from (u i).property
    choose c hc using fun i => show ∃ c : ℝ, ∀ j, |g i j| ≤ c from (u i).val.property
    refine le_of_amortized (∑ i, c i) fun n _ => ?_
    let m (i : Fin k) := ⌊n * (a i).val⌋₊
    have ht : ∑ i, m i • f i ∈ tests :=
      tests.sum_mem fun i _ => tests.nsmul_mem (hf i) (m i)
    rw [mul_zero]
    refine hsup _ ht _ fun j => ?_
    change _ ≤ n * b + _
    rw [Finset.sum_apply, ← expansion j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc]
    exact round_le (mul_nonneg n.cast_nonneg (a i).property) (hfg i j) (hc i j)

  have dense (y : B) : ∃ x : p.domain, x.val + y ∈ C := by
    obtain ⟨c, hc⟩ := y.property
    refine ⟨constants.rangeRestrict c, PointedCone.subset_hull ⟨0, h0, fun j => ?_⟩⟩
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (hc j)).1
  obtain ⟨g, hp, hg⟩ := riesz_extension C p nonneg dense
  obtain ⟨e, he⟩ := g.exists_extend
  have agree (x : B) : e x.val = g x := LinearMap.congr_fun he x
  have positive (x : B) (f : I → ℝ) (hf : Test f) (h : f ≤ x.val) : 0 ≤ e x.val :=
    (hg x (PointedCone.subset_hull ⟨f, hf, h⟩)).trans_eq (agree x).symm
  let E : Mean I := {
    avg := e
    const := fun c => (agree (constants c)).trans (hp (constants.rangeRestrict c))
    add := fun _ _ => map_add e ..
    const_mul := fun c _ => map_smul e c _
    mono := by
      intro f g hf hg h
      rw [← sub_nonneg, ← map_sub]
      exact positive ⟨g - f, hg.sub hf⟩ 0 h0 fun j => sub_nonneg.mpr (h j)
  }
  exact ⟨E, fun f hf hb => positive ⟨f, hb⟩ f hf le_rfl⟩

end Mean

end OAI.NumberTheory.RankCircuits
