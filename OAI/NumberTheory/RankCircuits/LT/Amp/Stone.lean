/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Defs
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

def linear (A : Amp X) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := A f
  map_add' f g := A.eval_add f.continuous g.continuous
  map_smul' c f := A.eval_left c f.continuous

/-- Multiplicative family of tests. -/
structure Tests (P : (X → ℂ) → Prop) : Prop where
  cont : ∀ ⦃f⦄, P f → Continuous f
  one : P (fun _ => 1)
  mul : ∀ ⦃f g⦄, P f → P g → P (fun x => f x * g x)
  conj : ∀ ⦃f⦄, P f → P (fun x => star (f x))

variable {P : (X → ℂ) → Prop}

open scoped Pointwise in
/-- Products and conjugates of tests are already tests, so only linear combinations remain. -/
lemma Tests.adjoin_eq_span (T : Tests P) :
    (StarAlgebra.adjoin ℂ {g : C(X, ℂ) | P g}).toSubalgebra.toSubmodule =
      Submodule.span ℂ {g : C(X, ℂ) | P g} := by
  let M : Submonoid C(X, ℂ) := {
    carrier := {g | P g}
    one_mem' := T.one
    mul_mem' := fun hf hg => T.mul hf hg
  }
  have hc : star (M : Set C(X, ℂ)) ⊆ M := Set.star_subset.mpr fun _ h => T.conj h
  change (StarAlgebra.adjoin ℂ (M : Set C(X, ℂ))).toSubalgebra.toSubmodule =
    Submodule.span ℂ (M : Set C(X, ℂ))
  rw [StarAlgebra.adjoin_eq_span, Set.union_eq_self_of_subset_right hc, M.closure_eq]

/-- Approximation of functions separated by tests on a compact. -/
lemma Tests.approx (T : Tests P) (hs : IsCompact s)
    (hf : ContinuousOn f s)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ Submodule.span ℂ {u : C(X, ℂ) | P u}, ∀ x ∈ s, dist (f x) (g x) ≤ ε := by
  have := isCompact_iff_compactSpace.mp hs
  -- Pass to the compact image of the tests, where they separate points.
  let q : s → {g // P g} → ℂ := fun x g => g.1 x
  have cq : Continuous q :=
    continuous_pi (fun g => (T.cont g.2).comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp (isCompact_range cq)
  let p : C(s, Set.range q) := ⟨Set.rangeFactorization q,cq.subtype_mk _⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap
    p.continuous Set.rangeFactorization_surjective
  let v : C(s,ℂ) := ⟨_,hf.domRestrict⟩
  have e : Function.FactorsThrough v p := fun x y eq =>
    hsep x x.2 y y.2 (fun _ h => congrFun (congrArg Subtype.val eq) ⟨_,h⟩)
  let w := hp.lift v e
  have ew (x : s) : w (p x) = f x :=
    ContinuousMap.congr_fun (hp.lift_comp v e) x
  -- Pull back along p and compare with the restriction of the test algebra to s.
  let inclusion : C(s, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let restrict := ContinuousMap.compStarAlgHom' ℂ ℂ inclusion
  let pull := ContinuousMap.compStarAlgHom' ℂ ℂ p
  let D := StarAlgebra.adjoin ℂ {g : C(X, ℂ) | P g}
  let E := (D.map restrict).comap pull
  have sep : E.SeparatesPoints := by
    intro x y h
    obtain ⟨g, hg⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne h)
    let a : C(Set.range q, ℂ) := ⟨_, (continuous_apply g).comp continuous_subtype_val⟩
    have ha : a ∈ E :=
      ⟨⟨g.1, T.cont g.2⟩, StarAlgebra.subset_adjoin ℂ _ g.2, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, hg⟩
  have hw : w ∈ E.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
    trivial
  change w ∈ closure (E : Set C(Set.range q, ℂ)) at hw
  obtain ⟨a, ⟨g, hg, e'⟩, b⟩ := Metric.mem_closure_iff.mp hw ε hε
  rw [← T.adjoin_eq_span]
  refine ⟨g, hg, fun x hx => ?_⟩
  have eg : g x = a (p ⟨x, hx⟩) := ContinuousMap.congr_fun e' ⟨x, hx⟩
  rw [eg]
  simpa only [ew] using (ContinuousMap.dist_le hε.le).mp b.le (p ⟨x, hx⟩)

lemma Tests.vanish (T : Tests P) (h : ∀ g, P g → A g = 0)
    (hs : IsCompact s) (H : A.Bound C s)
    (hf : Continuous f)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y) :
    A f = 0 := by
  have vanishes : Submodule.span ℂ {g : C(X, ℂ) | P g} ≤ LinearMap.ker A.linear :=
    Submodule.span_le.mpr fun g hg => h g hg
  have b (ε : ℝ) (hε : 0 < ε) : dist (A f) 0 ≤ C * ε := by
    obtain ⟨g,hg,e⟩ := T.approx hs hf.continuousOn hsep hε
    have zg : A g = 0 := vanishes hg
    simpa only [zg] using H.dist hf g.continuous hε.le e
  have t : Tendsto (fun ε => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (C*0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall b)

lemma Tests.eval_eq (T : Tests P) (h : ∀ g, P g → A g = B g)
    (hf : Continuous f)
    (hsep : ∀ x y, (∀ g, P g → g x = g y) → f x = f y) :
    A f = B f := by
  obtain ⟨_,_,hs,H⟩ := (A-B).bounded
  rw [← sub_eq_zero, ← sub_apply]
  exact T.vanish (fun g p => sub_eq_zero.mpr (h g p)) hs H hf
    (fun x _ y _ => hsep x y)

lemma Tests.ext_amp (T : Tests P) (hsep : ∀ x y, (∀ g, P g → g x = g y) → x = y)
    (h : ∀ g, P g → A g = B g) : A = B :=
  ext fun f hf => T.eval_eq h hf fun x y e => congrArg f (hsep x y e)

end OAI.NumberTheory.RankCircuits.LT.Amp
