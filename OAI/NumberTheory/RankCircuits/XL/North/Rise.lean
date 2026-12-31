/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Snow

/-! Action on the overfield. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

lemma v_sub_rev (x y : ℂ) : v p (x - y) = v p (y - x) := by
  rw [← neg_sub, AbsoluteValue.map_neg]

lemma v_triangle (x y z : ℂ) : v p (x - z) ≤ max (v p (x - y)) (v p (y - z)) := by
  rw [← sub_add_sub_cancel x y z]
  exact v_nonarch p _ _

private lemma eq_by_approx (f g : ℂ →ₐ[ℚ] ℂ)
    (hf : ∀ x, v p (f x) = v p x) (hg : ∀ x, v p (g x) = v p x)
    (x : ℂ) (h : ∀ ε : ℝ, 0 < ε → ∃ y, f y = g y ∧ v p (x - y) < ε) :
    f x = g x := by
  by_contra hne
  obtain ⟨y,hy,hlt⟩ := h _ ((v p).pos (sub_ne_zero.mpr hne))
  apply (v_triangle p (f x) (f y) (g x)).not_gt
  rw [← map_sub, hf, hy, v_sub_rev p (g y), ← map_sub, hg, max_self]
  exact hlt

lemma rise_arch (g : GLoc p) (x : QB) : rise p g (arch x) = arch (loc p g x) := by
  rw [← pour_via p x, rise_pour, ← via_loc, pour_via]

lemma resC_rise (g : GLoc p) : resC (rise p g) = loc p g :=
  DFunLike.ext _ _ fun x => arch.injective (by rw [arch_resC, rise_arch])

lemma rise_fix {g : GLoc p} (hg : g ∈ inertia p) {x : ℂ} (hx : x ∈ snow p) :
    rise p g x = x :=
  eq_by_approx p (rise p g).toAlgHom 1 (v_rise p g) (fun _ => rfl) x fun _ he => by
    obtain ⟨y,hy,h⟩ := approx_snow p hx he
    refine ⟨_,?_,h⟩
    change rise p g (pour p y) = pour p y
    rw [rise_pour, hy g hg]

lemma v_big : ∃ x ∈ snow p, 1 < v p x := by
  obtain ⟨x,hx⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
  refine ⟨_, pour_mem_snow p (fun g _ => g.commutes x), ?_⟩
  rwa [v_pour, norm_algebraMap']

lemma rise_onto (f : Gal(ℂ/ℚ)) (hf : ∀ x ∈ snow p, f x = x) :
    ∃ g ∈ inertia p, rise p g = f := by
  let f₀ : Gal(ℂ/snow p) := { f with commutes' := fun x => hf _ x.2 }
  have norm : ∀ x, v p (f x) = v p x :=
    (total_transfer _ (v_nonarch p) (complete_snow p) (v_big p)).1 f₀
  let := (pour p).toAlgebra
  let := ((pour p).comp (algebraMap ℚ_[p] (QL p))).toAlgebra
  have : IsScalarTower ℚ_[p] (QL p) ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

  let f₁ : Gal(ℂ/ℚ_[p]) :=
    { f with commutes' := fun x => hf _ (pour_mem_snow p (fun g _ => g.commutes x)) }
  let g : GLoc p := f₁.restrictNormal (QL p)
  have comm (x : QL p) : pour p (g x) = f (pour p x) := f₁.restrictNormal_commutes _ x
  refine ⟨g,?_,?_⟩
  · have : (IntermediateField.fixedField (inertia p)).fixingSubgroup = inertia p :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_,isClosed_inertia p⟩
    rw [← this, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (pour p).injective ((comm x).trans
      (hf _ (pour_mem_snow p ((IntermediateField.mem_fixedField_iff ..).mp hx))))
  · apply DFunLike.ext
    intro x
    apply eq_by_approx p (rise p g).toAlgHom f.toAlgHom (v_rise p g) norm
    intro ε he
    obtain ⟨y, hy⟩ := approx p x he
    exact ⟨_, (rise_pour p g y).trans (comm y), hy⟩

scoped instance : IsAlgClosure (snow p) ℂ := ⟨inferInstance, inferInstance⟩
scoped instance : IsGalois (snow p) ℂ := ⟨⟩

lemma finite_rise (x : ℂ) : (Set.range (fun g : inertia p => rise p g x)).Finite := by
  -- Inertia acts through the Galois group over the complete unramified base.
  apply (locally_eval (snow p) x).range_finite.subset
  rintro _ ⟨g, rfl⟩
  exact ⟨{ rise p g with commutes' := fun y => rise_fix p g.2 y.2 }, rfl⟩
