/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Realize
public import OAI.NumberTheory.RankCircuits.Grid.Array

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

namespace Oracle
variable {full : Prop} (ω : Observer full)

/-! The master oracle evaluates linearly. -/

@[simp] theorem Observer.eval_const (x : ℝˢ) : ω.eval (iconst _ x) = x := by
  obtain ⟨σ,h,_,e⟩ := ω.realize _ _ (fits_singleton (★(fun _ : World => x) : Hy Reader)) fits_empty
  rw [e _ (by standardize; simp)]
  standardize with h
  exact h.const x

@[simp] theorem Observer.eval_add (f g : Read) : ω.eval (f + g) = ω.eval f + ω.eval g := by
  classical
  obtain ⟨σ,_,_,e⟩ := ω.realize _ _
    ((fits_singleton (★(f+g) : Hy Reader)).union
      ((fits_singleton (★(f) : Hy Reader)).union (fits_singleton (★(g) : Hy Reader)))) fits_empty
  rw [e (f+g) (by standardize; simp),e f (by standardize; simp),e g (by standardize; simp)]
  standardize
  exact σ.map_add _ _

@[simp] theorem Observer.eval_smul (x : ℝˢ) (f : Read) : ω.eval (x • f) = x * ω.eval f := by
  classical
  obtain ⟨σ,_,_,e⟩ := ω.realize _ _
    ((fits_singleton (★(x • f) : Hy Reader)).union (fits_singleton (★(f) : Hy Reader))) fits_empty
  rw [e (x • f) (by standardize; simp),e f (by standardize; simp)]
  standardize
  exact σ.map_smul _ _

def Observer.functional : Read →ₗ[ℝˢ] ℝˢ where
  toFun := ω.eval
  map_add' := ω.eval_add
  map_smul' := ω.eval_smul

@[simp] theorem Observer.functional_apply (f : Read) : ω.functional f = ω.eval f := rfl

@[simp] theorem Observer.eval_zero : ω.eval 0 = 0 := ω.functional.map_zero
@[simp] theorem Observer.eval_neg (f : Read) : ω.eval (-f) = -ω.eval f := map_neg ω.functional f
@[simp] theorem Observer.eval_sub (f g : Read) : ω.eval (f-g) = ω.eval f - ω.eval g := map_sub ω.functional f g

/-! ### Positivity -/

@[internal] def Bounded (f : Read) := ∃ b, ∀ w, |f w| ≤ b

theorem bounded_const (x : ℝˢ) : Bounded (iconst _ x) :=
  ⟨|x|, fun _ => by simp⟩

variable {f g : Read}

theorem Bounded.neg (hf : Bounded f) : Bounded (-f) :=
  hf.imp fun _ h w => by rw [Arr.neg_apply,abs_neg]; exact h w

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (f+g) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a+b,fun w => by
    rw [Arr.add_apply]
    exact (abs_add_le ..).trans (add_le_add (ha w) (hb w))⟩

theorem Bounded.sub (hf : Bounded f) (hg : Bounded g) : Bounded (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Bounded.smul (hf : Bounded f) (x : ℝˢ) : Bounded (x • f) :=
  let ⟨a,ha⟩ := hf
  ⟨|x| * a,fun w => by
    rw [Arr.smul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_left (ha w) (abs_nonneg _)⟩

/-- A world including the given tickets, within the size budget. -/
@[internal] def Good (t w : Worlds) := rcard w ≤ width ∧ ★(t ⊆ w)

variable {t : Worlds}

theorem Observer.eval_nonneg_on (ready : full) (ht : Fits t) (hf : Bounded f)
    (h : ∀ w, Good t w → 0 ≤ f w) : 0 ≤ ω.eval f := by
  obtain ⟨σ,_,n,e⟩ := ω.realize _ _ (fits_singleton (★(f) : Hy Reader)) ht
  specialize n ready
  rw [e f (by standardize; simp)]
  standardize with n hf h
  obtain ⟨b,hb⟩ := hf
  exact n.positive _ b hb h

theorem Observer.eval_mono_on (ready : full) (ht : Fits t) (hf : Bounded f) (hg : Bounded g)
    (h : ∀ w, Good t w → f w ≤ g w) : ω.eval f ≤ ω.eval g := by
  rw [← sub_nonneg,← ω.eval_sub]
  apply ω.eval_nonneg_on ready ht (hg.sub hf)
  intro w hw
  rw [Arr.sub_apply,sub_nonneg]; exact h w hw

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
