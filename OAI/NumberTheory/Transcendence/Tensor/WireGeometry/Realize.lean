/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import Mathlib.Topology.MetricSpace.Bounded

/-! # Realization in geodesic metric spaces

A compactness argument. Every finite seed metric in the family embeds into
a Busemann convex geodesic metric space with all finite configurations in
the family.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set

variable {I J : Type}

public theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y

public theorem Distance.of_pull_eq
    {d : Distance J} {e : Distance I} {f : I → J} (h : d.pull f = e) (x y : I)
    : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y

public theorem Distance.continuous_pull (f : I → J)
    : Continuous (fun d : Distance J => d.pull f) := by
  unfold pull; fun_prop

/-- All finite samples belong to F. -/
@[expose]
public def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)

variable {F : Family}

public theorem Local.laws {d : Distance I} (h : Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x, y])).comm 0 1
  triangle x y z := (F.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7

theorem local_closed : IsClosed {d : Distance I | Local F d} := by
  simp only [Local, Set.ofPred_forall]
  exact isClosed_iInter fun J =>
    isClosed_iInter fun _ =>
      isClosed_iInter fun _ =>
        isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)

/-! ## Compactness -/

public inductive Term (I : Type) where
  | leaf (i : I)
  | mix (a b : Term I) (t : Icc (0 : ℝ) 1)

def Term.height : Term I → ℕ
  | .leaf _ => 0
  | .mix a b _ => max a.height b.height + 1

/-- Construct a geodesic hull by compactness, inserting one point at a time. -/
public theorem realize_hull.{u}
    {I : Type} [Fintype I] [Nonempty I]
    {P : Type → Type u} [TopologicalSpace (P (Term I))] [TopologicalSpace (P I)] [T2Space (P I)]
    (pull : ∀ {A B : Type}, P B → (A → B) → P A) (pull_id : ∀ (p : P I), pull p id = p)
    (pull_comp
      : ∀ {A B C : Type} (p : P C) (f : B → C) (g : A → B), pull (pull p f) g = pull p (f ∘ g))
    (d : ∀ {A : Type}, P A → Distance A)
    (d_pull : ∀ {A B : Type} (p : P B) (f : A → B), d (pull p f) = (d p).pull f)
    (ok : ∀ {A : Type} [Fintype A] [Nonempty A], P A → Prop)
    (S : ℝ → Set (P (Term I))) (hS : ∀ M, IsCompact (S M))
    (hcont_d : ∀ x y : Term I, Continuous (fun p : P (Term I) => d p x y))
    (hcont_leaf : Continuous (fun p : P (Term I) => pull p .leaf))
    (hlaws : ∀ {A : Type} [Fintype A] [Nonempty A] {p : P A}, ok p → WireLaws (d p))
    (hpseudo : ∀ {M : ℝ} (p : P (Term I)), p ∈ S M → IsPseudo (d p))
    (hmem : ∀ {A : Type} [Fintype A] [Nonempty A] {M : ℝ} {p : P A},
      ok p → (∀ x y, d p x y ≤ M) → ∀ f : Term I → A, pull p f ∈ S M)
    (hins : ∀ {A : Type} [Fintype A] [Nonempty A] {p : P A},
      ok p
        → ∀ (a b : A) (t : Icc (0 : ℝ) 1), ∃ q : P (Option A),
          ok q ∧ pull q some = p ∧ Between (d q) (some a) (some b) none t)
    {p₀ : P I} (hp₀ : ok p₀)
    : ∃ (X : Type) (_ : MetricSpace X) (π : Term I → X) (q : P (Term I)) (M : ℝ),
      q ∈ S M ∧ pull q .leaf = p₀ ∧ Function.Surjective π ∧ (∀ x y, dist (π x) (π y) = d q x y)
        ∧ ∀ x y : X, ∀ t : Icc (0 : ℝ) 1, ∃ z : X, Between dist x y z t := by
  classical
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry (d p₀))).bddAbove
  let z (v : Term I × Term I × Icc (0 : ℝ) 1) : Term I := .mix v.1 v.2.1 v.2.2
  let req (v : Term I × Term I × Icc (0 : ℝ) 1) : Set (P (Term I)) :=
    {q | Between (d q) v.1 v.2.1 (z v) v.2.2}
  have req_closed v : IsClosed (req v) :=
    (isClosed_eq (hcont_d ..) (continuous_const.mul (hcont_d ..))).inter
      (isClosed_eq (hcont_d ..) (continuous_const.mul (hcont_d ..)))
  have finite (s : Finset (Term I × Term I × Icc (0 : ℝ) 1))
      : ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (p : P A) (f : Term I → A),
        ok p ∧ (∀ x y, d p x y ≤ M) ∧ pull p (f ∘ .leaf) = p₀ ∧ ∀ v ∈ s, pull p f ∈ req v := by
    -- Add a mix of maximal height. No requested mix can use it as an input.
    induction s using Finset.induction_on_max_value (fun v => (z v).height) with
    | empty =>
      let f : Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I, inferInstance, inferInstance, p₀, f, hp₀,
        fun x y => hM (mem_range_self (x, y)), pull_id p₀, by simp⟩
    | insert v s fresh hmax ih =>
      obtain ⟨a, b, t⟩ := v
      obtain ⟨A, _, _, p, f, hp, hpM, hl, hr⟩ := ih
      obtain ⟨q, hq, hqs, hz⟩ := hins hp (f a) (f b) t
      have hd' := Distance.of_pull_eq ((d_pull q some).symm.trans (congrArg d hqs))
      let f' (u : Term I) := if u = a.mix b t then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q, f', hq, ?_, ?_, ?_⟩
      · -- Old sites follow constant segments, so joint convexity preserves the diameter bound.
        have h := hlaws hq
        have seg (x : Option A) :
            Between (d q) (some (x.getD (f a))) (some (x.getD (f b))) x t := by
          cases x with
          | none => exact hz
          | some x => simp [Between, h.self]
        intro x y
        apply (h.convex _ _ _ _ _ _ _ t.2 (seg x) (seg y)).trans
        rw [hd', hd']
        exact (Convex.combo_le_max _ _ (sub_nonneg.mpr t.2.2) t.2.1
          (sub_add_cancel 1 _)).trans (max_le (hpM ..) (hpM ..))
      · have leaves : f' ∘ .leaf = some ∘ (f ∘ .leaf) := by
          funext i
          simp [f']
        rw [leaves, ← pull_comp, hqs, hl]
      · have inputs (x y : Term I) (u : Icc (0 : ℝ) 1)
            (bound : (x.mix y u).height ≤ (a.mix b t).height) :
            f' x = some (f x) ∧ f' y = some (f y) := by
          rw [Term.height] at bound
          have hx : x ≠ a.mix b t := ne_of_apply_ne Term.height (by omega)
          have hy : y ≠ a.mix b t := ne_of_apply_ne Term.height (by omega)
          simp [f', hx, hy]
        rw [Finset.forall_mem_insert]
        constructor
        · obtain ⟨ha, hb⟩ := inputs a b t le_rfl
          have newSite : f' (a.mix b t) = none := ite_eq_left rfl
          change Between (d (pull q f')) a b (a.mix b t) t
          simpa only [d_pull, Between, Distance.pull, ha, hb, newSite] using hz
        · rintro ⟨x, y, u⟩ hw
          obtain ⟨hx, hy⟩ := inputs x y u (hmax _ hw)
          have distinct : x.mix y u ≠ a.mix b t := by
            intro eq
            obtain ⟨rfl, rfl, rfl⟩ := Term.mix.inj eq
            exact fresh hw
          have oldSite : f' (x.mix y u) = some (f (x.mix y u)) := ite_eq_right distinct
          have r : Between (d (pull p f)) x y (x.mix y u) u := hr _ hw
          change Between (d (pull q f')) x y (x.mix y u) u
          simpa only [d_pull, Between, Distance.pull, hx, hy, oldSite, hd'] using r
  have hc : IsCompact (S M ∩ {q : P (Term I) | pull q .leaf = p₀}) :=
    (hS M).inter_right (isClosed_eq hcont_leaf continuous_const)
  obtain ⟨q, ⟨hqS, hql⟩, hreq⟩ :=
    hc.inter_iInter_nonempty req req_closed fun s => by
      obtain ⟨A, _, _, p, f, hp, hpM, hl, hr⟩ := finite s
      rw [← pull_comp] at hl
      exact ⟨pull p f, ⟨hmem hp hpM f, hl⟩, mem_iInter₂.mpr hr⟩
  let := (hpseudo q hqS).space
  let X := SeparationQuotient (Term I)
  let π : Term I → X := SeparationQuotient.mk
  have hp : Function.Surjective π := SeparationQuotient.surjective_mk
  refine ⟨X, inferInstance, π, q, M, hqS, hql, hp, fun _ _ => rfl, fun x y t => ?_⟩
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  exact ⟨π (z (a, b, t)), mem_iInter.mp hreq (a, b, t)⟩

/-! ## Passing to a metric space -/

variable [Fintype I] [Nonempty I]

public theorem Family.realize (F : Family) {d : Distance I} (hd : F.good d)
    : ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
      Local F (dist : Distance X) ∧ (∀ x y, dist (f x) (f y) = d x y) ∧
      ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, Between dist x y z t := by
  obtain ⟨X, _, π, e, _, ⟨-, he⟩, hl, hp, hiso, hbet⟩ :=
    realize_hull (P := Distance) Distance.pull
      (fun _ => rfl)
      (fun _ _ _ => rfl)
      id
      (fun _ _ => rfl)
      F.good
      (fun M => {e | ∀ x y, e x y ∈ Icc 0 M} ∩ {e | Local F e})
      (fun _ =>
        (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
          local_closed)
      (fun _ _ => by fun_prop)
      (Distance.continuous_pull Term.leaf) F.laws
      (fun _ h => (Local.laws h.2).toIsPseudo)
      (fun he hle f => ⟨fun _ _ => ⟨(F.laws he).nonneg _ _, hle ..⟩, fun p => F.pull he (f ∘ p)⟩)
      (fun he a b t => F.insert he a b t t.2)
      hd
  have hX : Local F (dist : Distance X) := fun {_ _ _} p => by
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm,
      show Distance.pull dist (π ∘ q) = e.pull q from funext fun x => funext fun y => hiso ..]
    exact he q
  refine ⟨
    X,
    inferInstance,
    π ∘ Term.leaf,
    hX,
    fun x y => (hiso ..).trans (Distance.of_pull_eq hl x y),
    fun x y t ht => hbet x y ⟨t, ht⟩
  ⟩

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
