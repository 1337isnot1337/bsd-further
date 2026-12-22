/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Sigma
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.OuterMean

open Filter OAI.NumberTheory.RankCircuits

variable {I J : Type*}

public abbrev Fiber (I : Type*) (u : Ultrafilter J) :=
  {v : Ultrafilter (J × I) // v.map Prod.fst = u}

variable (u : Ultrafilter J) (M : J → Mean I)

/--
Outer mean with reverse Fatou property, for the fiber of ultrafilters above `u`.

The eventual finite bound in the first hypothesis is one-sided and
uniform (`C`). Absolute boundedness on each row need not be uniform.
All limit inequalities are phrased in terms of strict upper bounds
to permit extended limits.
-/
public abbrev Fatou (N : Mean (Fiber I u)) : Prop :=
  ∀ (s : ℕ → J → I → ℝ) (b : Fiber I u → ℝ) (C : ℝ),
    (∀ᶠ n in atTop, ∀ᶠ j in u, Mean.Bounded (s n j) ∧ ∀ i, s n j i ≤ C) → Mean.Bounded b
      → (∀ v x, b v < x → ∀ᶠ n in atTop, ∀ᶠ (p : J × I) in v.1, s n p.1 p.2 ≤ x)
      → ∀ y, N.avg b < y → ∀ᶠ n in atTop, ∀ᶠ j in u, (M j).avg (s n j) ≤ y

public theorem exists_fatou : ∃ N, Fatou u M N := by
  obtain ⟨N, hN⟩ := TPM.Typical.exists_fatou (P := fun _ => I) u M
  let f (v : TPM.Typical (P := fun _ => I) u M) : Fiber I u :=
    ⟨v.f.map (fun p => (p.1,p.2)), by rw [Ultrafilter.map_map]; exact v.fst⟩
  exact ⟨N.map f, fun s b C hs hb h =>
    hN s (b ∘ f) C hs (hb.comp f) (fun v => h (f v))⟩

/-- A property verified on every fiber element holds uniformly row-wise, eventually. -/
public theorem fiber_uniform
    {g : J → I → Prop} (h : ∀ v : Fiber I u, ∀ᶠ (p : J × I) in v.1, g p.1 p.2)
    : ∀ᶠ j in u, ∀ i, g j i := by
  by_contra he
  have hx : ∀ᶠ j in u, ∃ i, ¬ g j i := by
    simpa only [not_forall] using Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  obtain ⟨f, hf⟩ := hx.choice
  have hh :=
    h ⟨
      u.map (fun j => (j, f j)),
      by
        rw [Ultrafilter.map_map]
        exact Ultrafilter.map_id u
    ⟩
  change ∀ᶠ j in u, g j (f j) at hh
  obtain ⟨_, hj, hj'⟩ := (hf.and hh).exists
  exact hj hj'

end OAI.NumberTheory.BSD.RADCOM.C02.OuterMean
