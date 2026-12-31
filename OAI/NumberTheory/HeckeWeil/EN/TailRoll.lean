/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Split

/-!
# Tail flips and split projection

Here the split product is closure of states with eventual fixing under certain
partial flips. A nonempty closed geoconvex tail-invariant set reduces
the split projection, because projection onto the set preserves
eventual fixing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.Extract

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {s : Scale} {G : Geo s} {A B C : Reg s}

lemma dist_projects {X : Type*} [MetricSpace X] {K : Set X} {x z p : X}
    (hp : Projects K z p) (hx : x ∈ K) : dist x p ≤ dist x z := by
  rw [dist_comm, dist_comm _ z]
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (hp.sq_le hx)) dist_nonneg

/-- Flip data on state spaces. The action `part` on `AB` represents acting on the
`A` factor (while `full` acts on the whole register). -/
structure Tail (G : Geo s) where
  /-- Full-register action. -/
  full (n : ℕ) {A : Reg s} : G A → G A
  /-- Partial action on first factor. -/
  part (n : ℕ) {A B : Reg s} : G (A ×ₑ B) → G (A ×ₑ B)
  iso (n : ℕ) (A B : Reg s) : Isometry (part n (A := A) (B := B))
  ten (n : ℕ) {A B : Reg s} (x : G A) (y : G B) : part n (x ⊗ₑ y) = full n x ⊗ₑ y
  /-- Reassociating a spectator leaves the flip on the first register unchanged. -/
  assoc (n : ℕ) {A B C : Reg s} (x : G (A ×ₑ B)) (z : G C) :
    part n ((Gate.assoc _ _ _).act (x ⊗ₑ z)) =
      (Gate.assoc _ _ _).act (part n x ⊗ₑ z)
  dense (A : Reg s) : Dense {x : G A | ∀ᶠ n in atTop, full n x = x}
  factor {A B : Reg s} {x : G (A ×ₑ B)} (h : ∀ᶠ n in atTop, part n x = x) :
    x ∈ splitSet G A B

namespace Tail

variable (t : Tail G)

/-- Eventually fixed under the full actions. -/
def Fixed (x : G A) := ∀ᶠ n in atTop, t.full n x = x

lemma fixed_ten {a : G A} (ha : t.Fixed a) (b : G B) :
    ∀ᶠ n in atTop, t.part n (a ⊗ₑ b) = a ⊗ₑ b :=
  ha.mono fun _ e => by rw [ten, e]

@[elab_as_elim]
lemma induct {P : G A → Prop} (a : G A) (hc : IsClosed {x | P x})
    (h : ∀ x, t.Fixed x → P x) : P a :=
  closure_minimal (fun {x} => h x) hc (t.dense A a)

lemma projected_mem {K : Set (G (A ×ₑ B))} (hc : IsClosed K) (hv : Geoconvex K)
    (hi : ∀ᶠ n in atTop, Set.MapsTo (t.part n) K K) {x} (hx : x ∈ K) :
    projected x ∈ K := by
  have p := hv.projects hc.isComplete ⟨_, hx⟩
  have c := (hv.lipschitz_project hc.isComplete ⟨_, hx⟩).continuous
  have m (b : G B) (a : G A) : project K (a ⊗ₑ b) ∈ splitSet G A B := by
    refine t.induct a
      (closedEmbedding_tensor.isClosed_range.preimage
        (c.comp (show Continuous (· ⊗ₑ b) by fun_prop))) ?_
    intro a ha
    apply t.factor
    filter_upwards [hi, t.fixed_ten ha b] with n hi e
    exact (p _).unique (hi (p _).mem) (by
      conv_lhs => lhs; rw [← e]
      exact ((t.iso n A B).dist_eq _ _).le)
  -- Thus projecting `projected x` onto `K` can't change it.
  have eq := (projects_split x).unique (m _ _) (dist_projects (p (projected x)) hx)
  exact eq ▸ (p (projected x)).mem

/-- Project from the split `A|BC` to `AB|C`. If the tail fixes the A factor,
uniqueness of projection passes this symmetry to the AB factor, so it splits. -/
lemma split_assoc_mem {a : G A} (ha : t.Fixed a) (b : G (B ×ₑ C)) :
    (split ((Gate.assoc A B C).symm.act (a ⊗ₑ b))).1 ∈ splitSet G A B := by
  let g := Gate.assoc A B C
  let w := g.symm.act (a ⊗ₑ b)
  apply t.factor
  filter_upwards [t.fixed_ten ha b] with n e
  have fixed : t.part n (g.act w) = g.act w := by
    rwa [show g.act w = a ⊗ₑ b from g.act_symm_act _]
  have eq : t.part n (split w).1 ⊗ₑ (split w).2 = projected w := by
    apply (projects_split w).unique (tensor_mem ..)
    rw [← g.dist_act, ← t.assoc, ← fixed, (t.iso n _ _).dist_eq, g.dist_act]
    exact le_rfl
  rw [projected, tensor_inj] at eq
  exact eq.1

include t in
lemma group : GroupLaw G where
  spectator {A B C} x z := by
    apply split_eq
    intro a b
    refine t.induct a (isClosed_le continuous_const (by fun_prop)) ?_
    intro a ha
    rw [← Gate.act_assoc, Gate.dist_act, dist_tensor_left, Gate.dist_act_eq]
    -- Compare with the AB factor of the competitor's projection to AB|C.
    let w := (Gate.assoc A B C).symm.act (a ⊗ₑ b)
    apply ((projects_split x).dist_le (t.split_assoc_mem ha b)).trans
    have h := dist_sq_split (x ⊗ₑ z) w
    rw [split_tensor] at h
    exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) dist_nonneg

end Tail

end OAI.NumberTheory.HeckeWeil.Ent.Extract
