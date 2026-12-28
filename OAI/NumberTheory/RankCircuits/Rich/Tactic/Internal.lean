/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Primitives

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
variable {I : Obj.{u}}

attribute [rich] IsInternal.pair_internal

/- Reindexed primitive contexts. -/
variable {D : I → Obj.{v}}

namespace Boxed
variable {E : I → Obj}
variable {f : ∀ i, D i → E i}

/-- Pack a family of functions by currying its section on the extended context. -/
theorem pack (hD : IsInternal D) (hE : IsInternal E)
    (hf : Boxed (fun p : Extend D => f (Extend.index p) (hD.slot p))) :
    Boxed (fun i => ipack (f i)) := by
  obtain ⟨D, rfl⟩ := hD
  obtain ⟨E, rfl⟩ := hE
  let h := isInternal_arr D
  obtain ⟨a, u, ha⟩ := hf.sections
  -- The section at (i, k) takes values in the fibre over the first projection.
  have e : f = fun i k =>
      itransport _ _ (congrArg (fun j => E j) (h.index_pair i k)) (u.sec a (h.pair i k)) := by
    funext i k
    apply ibox_inj
    rw [ibox_itransport, ← congrFun ha]
    exact (h.apply_pair (fun i k => ibox (f i k)) i k).symm
  change Boxed (fun i => opack (f i))
  rw [e]
  unfold Boxed
  is_internal

/-- Packing functions is boxed if applying them to boxed inputs
(after internal reindexing) gives boxed outputs. Requires internal
domain and codomain families. -/
@[rich] theorem packed (hD : IsInternal D) (hE : IsInternal E)
    (hf : ∀ (J : Obj.{max u v}) (r : J → I), IsInternal r →
      ∀ k : ∀ j, D (r j), Boxed k → Boxed (fun j => f (r j) (k j))) :
    Boxed (fun i => ipack (f i)) :=
  pack hD hE (hf _ _ hD.index_internal _ hD.boxed_slot)

@[rich] theorem eq_pred {x y : ∀ i, D i} (hx : Boxed x) (hy : Boxed y) :
    IsPredicate (fun i => x i = y i) := by
  obtain ⟨D, rfl⟩ := hx.family
  obtain ⟨_, _, rfl⟩ := hx.sections
  obtain ⟨_, _, rfl⟩ := hy.sections
  is_internal

end Boxed

namespace IsPredicate

variable {p q : I → Prop}

theorem binary (hp : IsPredicate p) (hq : IsPredicate q) (f : Prop → Prop → Prop) :
    IsPredicate (fun i => f (p i) (q i)) := by
  apply (predicate_iff _).mpr
  convert RichMeta.internal_map₂ f ((predicate_iff _).mp hp) ((predicate_iff _).mp hq) using 1
  funext i
  rw [Lift.map₂_eq]
  standardize
  rfl

@[rich] theorem and (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ∧ q i) := hp.binary hq _

@[rich] theorem iff (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i ↔ q i) := hp.binary hq _

@[rich] theorem imp (hp : IsPredicate p) (hq : IsPredicate q) :
    IsPredicate (fun i => p i → q i) := hp.binary hq (fun a b => a → b)

end IsPredicate
