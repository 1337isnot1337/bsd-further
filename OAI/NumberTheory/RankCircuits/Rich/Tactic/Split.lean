/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Families
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Signs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

namespace RichRules
universe u v

section

variable {I : Obj.{u}} (α : I → Sort v)

/-- Generic (nondependent) ite rule. -/
@[rich_reduce] def IfRule (P : (∀ i, α i) → Prop) :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)] (x y : ∀ i, α i),
    IsPredicate p → P x → P y →
    P (fun i => if p i then x i else y i)

variable (P : ∀ (J : Obj.{u}) (r : J → I), (∀ j, α (r j)) → Prop)

/-- Generic dite rule. Roughly: for a family built by cases (internal
predicate), it suffices to handle each branch after internal reindexing
to land in that case. -/
@[rich_reduce] def DifRule :=
  ∀ (p : I → Prop) [∀ i, Decidable (p i)]
    (x : ∀ i, p i → α i) (y : ∀ i, ¬p i → α i),
    IsPredicate p →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, p (r j),
      P J r (fun j => x (r j) (h j))) →
    (∀ (J : Obj.{u}) (r : J → I), IsInternal r → ∀ h : ∀ j, ¬p (r j),
      P J r (fun j => y (r j) (h j))) →
    P I (fun i => i) (fun i => if h : p i then x i h else y i h)

variable {α P}

theorem DifRule.of_split (split : ∀ (q : IPred I) {x : ∀ i, α i},
    P (ISub q) ival (fun a => x (ival a)) →
    P (ISub (otherSide q)) ival (fun a => x (ival a)) →
    P I (fun i => i) x) : DifRule α P := by
  rintro p _ x y ⟨q,hq⟩ l r
  apply split q
  · have h : ∀ a : ISub q, p (ival a) := fun a => (hq _).mpr (ival_mem a)
    simpa only [dite_eq_left (h _)] using l _ ival (by is_internal) h
  · have h : ∀ a : ISub (otherSide q), ¬p (ival a) :=
      fun a => mt (hq _).mp (mem_other.mp (ival_mem a))
    simpa only [dite_eq_right (h _)] using r _ ival (by is_internal) h

theorem DifRule.ifRule (rule : DifRule α P)
    (pull : ∀ {x}, P I (fun i => i) x →
      ∀ (J : Obj.{u}) (r : J → I), IsInternal r → P J r (fun j => x (r j))) :
    IfRule α (P I (fun i => i)) := by
  intro p _ x y hp hx hy
  exact rule p (fun i _ => x i) (fun i _ => y i) hp
    (fun _ _ h _ => pull hx _ _ h) (fun _ _ h _ => pull hy _ _ h)

end

end RichRules

open RichRules
universe u v
variable {I : Obj} {G : Scale}

/-- Glue internal witnesses on complementary pieces. The condition on each
witness can be external, as it is for the value offered by a menu. -/
private theorem glue_internal {M : Obj} (q : IPred I) (P : I → M → Prop)
    (f : ISub q ⟶ᵢ M) (g : ISub (otherSide q) ⟶ᵢ M)
    (l : ∀ a, P (ival a) (f a)) (r : ∀ a, P (ival a) (g a)) :
    ∃ t : I ⟶ᵢ M, ∀ i, P i (t i) := by
  obtain ⟨t, left, right⟩ : ∃ t : I ⟶ᵢ M,
      (∀ a, t (ival a) = f a) ∧ (∀ a, t (ival a) = g a) := by
    standardize
    classical
    refine ⟨fun i => if h : q i then f ⟨i, h⟩ else g ⟨i, h⟩, ?_, ?_⟩
    · intro a
      simp [a.property]
    · intro a
      simp [a.property]
  refine ⟨t, fun i => ?_⟩
  by_cases h : i ∈ q
  · rw [← ival_isub i h, left]
    exact l _
  · rw [← ival_isub i (mem_other.mpr h), right]
    exact r _

theorem Reward.split (q : IPred I) {x : I → G.R}
    (l : Reward (fun a : ISub q => x (ival a)))
    (r : Reward (fun a : ISub (otherSide q) => x (ival a))) : Reward x := by
  obtain ⟨S, f, hf⟩ := l
  obtain ⟨T, g, hg⟩ := r
  refine ⟨S.inter T, ?_⟩
  exact glue_internal q (fun i m => Oracle.Offers (S.inter T) m (x i)) f g
    (fun a => (hf a).left T) (fun a => (hg a).right S)

theorem Penalty.split (q : IPred I) {x : I → G.R}
    (l : Penalty (fun a : ISub q => x (ival a)))
    (r : Penalty (fun a : ISub (otherSide q) => x (ival a))) : Penalty x :=
  Reward.split q l r

theorem TwoWay.split (q : IPred I) {x : I → G.R}
    (l : TwoWay (fun a : ISub q => x (ival a)))
    (r : TwoWay (fun a : ISub (otherSide q) => x (ival a))) : TwoWay x :=
  ⟨.split q l.1 r.1,.split q l.2 r.2⟩

theorem IsInternal.split {M : Obj} (q : IPred I) {x : I → M}
    (l : IsInternal (fun a : ISub q => x (ival a)))
    (r : IsInternal (fun a : ISub (otherSide q) => x (ival a))) : IsInternal x := by
  obtain ⟨f, hf⟩ := l
  obtain ⟨g, hg⟩ := r
  obtain ⟨t, ht⟩ := glue_internal q (fun i y => x i = y) f g (congrFun hf) (congrFun hg)
  exact ⟨t, funext ht⟩

theorem Boxed.split {D : I → Obj} (q : IPred I) {x : ∀ i, D i}
    (l : Boxed (fun a : ISub q => x (ival a)))
    (r : Boxed (fun a : ISub (otherSide q) => x (ival a))) : Boxed x :=
  IsInternal.split q l r

section

@[rich] theorem Reward.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Reward) :=
  DifRule.of_split Reward.split

end

section

@[rich] theorem Penalty.difRule : DifRule (fun _ : I => G.R) (fun _ _ => Penalty) :=
  DifRule.of_split Penalty.split

end

section

@[rich] theorem TwoWay.difRule : DifRule (fun _ : I => G.R) (fun _ _ => TwoWay) :=
  DifRule.of_split TwoWay.split

@[rich] theorem TwoWay.ifRule : IfRule (fun _ : I => G.R) TwoWay :=
  (TwoWay.difRule (I := I) (G := G)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {D : I → Obj}

@[rich] theorem Boxed.difRule : DifRule (fun i => (D i).El) (fun _ _ => Boxed) :=
  DifRule.of_split Boxed.split

@[rich] theorem Boxed.ifRule : IfRule (fun i => (D i).El) Boxed :=
  (Boxed.difRule (D := D)).ifRule (fun h _ _ hr => h.pull hr)

end

section
variable {α : I → Type u} {S : Space} [∀ i, Law (α i) S]

@[rich] theorem Petit.difRule : DifRule α (fun _ _ => Petit) :=
  DifRule.of_split Petit.split

@[rich] theorem Petit.ifRule : IfRule α Petit :=
  (Petit.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end

section
variable {I : Obj.{3}} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
  {U : RSpace} [∀ i, RLaw (α i) U]

@[rich] theorem Richly.difRule : DifRule α (fun _ _ => Richly) :=
  DifRule.of_split (fun q => Richly.split q)

@[rich] theorem Richly.ifRule : IfRule α Richly :=
  (Richly.difRule (α := α)).ifRule (fun h _ r hr => h.pull r hr)

end
