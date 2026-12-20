/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.QPrice
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

/-- Single state with price, at inverse temperature `k/t`. -/
structure State (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  t : ℕ
  pos : 0 < t
  price : QPrice S.Site v na (k / t)

/-- Convergence to the prescribed geometry. -/
structure Good {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (f : Filter (State S v na k)) : Prop where
  temp : Tendsto State.t f atTop
  step {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Tendsto (fun i => i.price.dist x y) f (𝓝 d)
  core (h : na = true) (R : ℝ) :
    ∀ᶠ i in f, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      i.price.dist (S.core x) (S.core y) = dist x y
  core_fast (x y : ℝ) :
    Tendsto (fun i => (i.price.dist (S.core x) (S.core y) - dist x y) * Real.log i.t) f (𝓝 0)

/-- Ultralimit price, indexed over all states (so all such
representatives themselves form a fixed type). -/
structure Rep (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  u : Ultrafilter (State S v na k)
  good : Good u.toFilter

abbrev Cold (S : Scene) := Rep S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
abbrev Hot (S : Scene) (p : Nat.Primes) := Rep S (NormedField.toAbsoluteValue (Cp p)) true
abbrev Warm (S : Scene) := Rep S (NormedField.toAbsoluteValue ℂ) false

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

/-- Convenient filter dot-notation. -/
abbrev Rep.f (P : Rep S v na k) := P.u.toFilter

section Flatten

variable {I : Type*} (u : Ultrafilter I) (p : I → Rep S v na k)

def Rep.bind : Rep S v na k where
  u := u.bind fun i => (p i).u
  good := by
    change Good (u.toFilter.bind fun i => (p i).f)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.temp hs
    · intro x y d h s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.step h hs
    · intro h R
      exact eventually_bind.mpr (.of_forall fun i => (p i).good.core h R)
    · intro x y s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.core_fast x y hs

lemma Rep.bind_eventually {q : State S v na k → Prop} :
    (∀ᶠ i in (Rep.bind u p).f, q i) ↔ ∀ᶠ j in u, ∀ᶠ i in (p j).f, q i :=
  eventually_bind

variable {X : Type*} [TopologicalSpace X] [RegularSpace X]
  {w : State S v na k → X} {f : Rep S v na k → X}

lemma Rep.tendsto_bind (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    Tendsto (f ∘ p) u (𝓝 (f (Rep.bind u p))) := by
  intro s hs
  obtain ⟨t,ht,hc,sub⟩ := exists_mem_nhds_isClosed_subset hs
  have : ∀ᶠ j in u, ∀ᶠ i in (p j).f, w i ∈ t :=
    (Rep.bind_eventually u p).mp ((h _).eventually ht)
  exact this.mono fun j hj => sub (hc.mem_of_tendsto (h _) hj)

lemma Rep.range_compact (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    IsCompact (range f) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have hh : ∀ᶠ x in l, ∃ y, f y = x := le_principal_iff.mp hl
  obtain ⟨x,y,_⟩ := hh.exists
  have : Nonempty (Rep S v na k) := ⟨y⟩
  choose! p hp using fun x (hx : ∃ y, f y = x) => hx
  exact ⟨_, mem_range_self _, tendsto_id'.mp
    ((Rep.tendsto_bind l p h).congr' (hh.mono hp))⟩

end Flatten

variable {K : Type} [Field K]

/-- On which coefficients/temperatures we test. -/
inductive Mode : {L : Type} → [Field L] →
    (K →+* L) → AbsoluteValue L ℝ → Bool → ℝ → Prop where
| cold (σ : Arch K) : Mode σ (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
| arch (σ : Arch K) (k : ℝ) (hk : 0 < k) : Mode σ (NormedField.toAbsoluteValue ℂ) false k
| fin {p : Nat.Primes} (σ : FinEmb K p) (k : ℝ) (hk : 0 < k) :
    Mode σ (NormedField.toAbsoluteValue (Cp p)) true k

end OAI.NumberTheory.RankCircuits.PF
