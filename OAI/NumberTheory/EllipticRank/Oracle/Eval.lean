/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs
public import OAI.NumberTheory.RankCircuits.Grid.Array

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

namespace Oracle
variable {full : Prop} (ω : Observer full)

/-! ## Realizing evaluations by internal forms

Request all readers in an identity at once, so the same linear form
evaluates both sides.
-/

@[internal] def applyForm (σ : Hy Form) (f : Read) : ℝˢ := ★(σ f)

theorem fits_read (f : Read) : Fits (★(({f} : Finset Reader))) := by
  apply Fits.ofBound (b := 1) (by trop)
  standardize
  simp

/-- A single set of polynomial size contains a testable family of readers. -/
theorem fits_readers {I : Obj} [Testable I] (f : I ⟶ᵢ Read) :
    ∃ s : Hy (Finset Reader), Fits s ∧ ∀ i : I, ★(f i ∈ s) := by
  obtain ⟨s, hs, mem⟩ := fits_range (★(f) : I ⟶ᵢ fixed Reader)
  refine ⟨s, hs, fun i => ?_⟩
  standardize with mem
  exact (mem _).mpr ⟨i, rfl⟩

@[legal] theorem Observer.legal_eval : Legal ω.eval := by
  legal_intro I f hf
  obtain ⟨f, rfl⟩ := hf.internal
  obtain ⟨s, hs, mem⟩ := fits_readers f
  obtain ⟨σ, _, _, e⟩ := ω.realize s _ hs fits_empty
  have h (i) : ω.eval (f i) = applyForm σ (f i) := by
    apply e
    standardize with mem
    exact mem i
  rw [funext h]
  legal

/-! The master oracle evaluates linearly. -/

@[simp] theorem Observer.eval_const (x : ℝˢ) : ω.eval (iconst _ x) = x := by
  obtain ⟨σ, h, _, e⟩ := ω.realize _ _ (fits_read (iconst _ x)) fits_empty
  rw [e (iconst _ x) (by
    standardize
    simp)]
  standardize with h
  exact h.const x

@[simp] theorem Observer.eval_add (f g : Read) : ω.eval (f + g) = ω.eval f + ω.eval g := by
  classical
  have hs := (fits_read (f + g)).union ((fits_read f).union (fits_read g))
  obtain ⟨σ, _, _, e⟩ := ω.realize _ _ hs fits_empty
  rw [e (f + g) ?_, e f ?_, e g ?_]
  · standardize
    exact σ.map_add _ _
  all_goals
    standardize
    simp

@[simp] theorem Observer.eval_smul (x : ℝˢ) (f : Read) : ω.eval (x • f) = x * ω.eval f := by
  classical
  have hs := (fits_read (x • f)).union (fits_read f)
  obtain ⟨σ, _, _, e⟩ := ω.realize _ _ hs fits_empty
  rw [e (x • f) ?_, e f ?_]
  · standardize
    exact σ.map_smul _ _
  all_goals
    standardize
    simp

def Observer.functional : Read →ₗ[ℝˢ] ℝˢ where
  toFun := ω.eval
  map_add' := ω.eval_add
  map_smul' := ω.eval_smul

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
  obtain ⟨σ, _, support, e⟩ := ω.realize _ t (fits_read f) ht
  have n := support ready
  rw [e f (by
    standardize
    simp)]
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
