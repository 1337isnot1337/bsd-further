/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.Spectrum.Cell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Scene
open scoped RealInnerProductSpace Pointwise

structure Frame (S : Scene) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [bs : BorelSpace E]
  apt : S.Apt E

attribute [instance] Frame.nag Frame.ips Frame.fd Frame.ms Frame.bs

variable {S : Scene}

def Frame.ofApt
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (a : S.Apt E)
    : Frame S where
  E := E
  apt := a

instance : Nonempty (Frame S) := ⟨Frame.ofApt (Classical.ofNonempty : S.Apt ℝ)⟩

abbrev Frame.M (F : Frame S) := FloorSpace F.E
abbrev Frame.H (F : Frame S) : F.M := Scene.up F.E
abbrev Frame.site (F : Frame S) (x : F.M) := F.apt.site x

/-- Cut regularity witness. -/
structure IsCut
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Set E) (x : E) (b : ℝ)
    : Prop where
  cell : IsCell U
  dir : x ≠ 0
  allowed : 0 ∈ U → b ≠ 0

namespace IsCut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Set E} {x : E} {b : ℝ}

lemma left (h : IsCut U x b) : IsCell (U ∩ half x b) :=
  h.cell.cut _ _ h.dir h.allowed

lemma flip (h : IsCut U x b) : IsCut U (-x) (-b) :=
  ⟨h.cell, neg_ne_zero.mpr h.dir, fun h0 => neg_ne_zero.mpr (h.allowed h0)⟩

lemma smul (h : IsCut U x b) {t : ℝ} (ht : 0 < t) : IsCut (t • U) x (t * b) :=
  ⟨h.cell.smul ht, h.dir, smul_allowed ht h.allowed⟩

end IsCut

/-- The cutting fences used in arbitrary charts and in frames. -/
@[ext] structure CutFence (E : Type) [Zero E] where
  u : E
  b : ℝ
  ne : u ≠ 0

section
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace CutFence

variable (f : CutFence E)

abbrev side := half f.u f.b

lemma zero_mem : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

@[simps] def flip : CutFence E := ⟨-f.u, -f.b, neg_ne_zero.mpr f.ne⟩

omit [InnerProductSpace ℝ E] in
@[simp] lemma flip_flip : f.flip.flip = f := by ext <;> simp

lemma disjoint : Disjoint f.side f.flip.side :=
  Set.disjoint_left.mpr (by simp [side]; exact fun _ h => h.le)

end CutFence

/-- Record the halfspaces in a sequence of regular cuts. -/
inductive CutPath : Set E → Finset (CutFence E) → Prop
  | start : CutPath univ ∅
  | cut {U s} (h : CutPath U s) (f : CutFence E) (ok : IsCut U f.u f.b) :
      CutPath (U ∩ f.side) (insert f s)

namespace CutPath

variable {U V : Set E} {s t : Finset (CutFence E)}

lemma cell (h : CutPath U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

lemma mem_iff (h : CutPath U s) (q) : q ∈ U ↔ ∀ f ∈ s, q ∈ f.side := by
  induction h with
  | start => simp
  | cut _ _ _ ih => simp [ih, and_comm]

lemma away (h : CutPath U s) (g : 0 ∉ U) : ∃ f ∈ s, f.b < 0 := by
  induction h with
  | start => simp at g
  | @cut U s _ f ok ih =>
    by_cases e : 0 ∈ U
    · exact ⟨f, Finset.mem_insert_self .., lt_of_le_of_ne
        (not_lt.mp fun h => g ⟨e, f.zero_mem.mpr h⟩) (ok.allowed e)⟩
    obtain ⟨_,hm,k⟩ := ih e
    exact ⟨_, Finset.mem_insert_of_mem hm, k⟩

lemma inter (h : CutPath U s) (g : CutPath V t) :
    CutPath (U ∩ V) (s ∪ t) := by
  induction g with
  | start => simpa
  | cut _ f ok ih =>
    rw [← Set.inter_assoc, Finset.union_insert]
    exact ih.cut f ⟨ih.cell, f.ne, fun e => ok.allowed e.2⟩

lemma single (f : CutFence E) (hf : f.b ≠ 0) : CutPath f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hf⟩

lemma exists_of_cell [Nontrivial E] (h : IsCell U) : ∃ s, CutPath U s := by
  induction h with
  | univ => exact ⟨_, .start⟩
  | empty =>
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    let f : CutFence E := ⟨x,1,hx⟩
    have h := (single f one_ne_zero).inter (single f.flip (neg_ne_zero.mpr one_ne_zero))
    rw [f.disjoint.inter_eq] at h
    exact ⟨_, h⟩
  | cut h x b hx hok ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_, g.cut ⟨x,b,hx⟩ ⟨h,hx,hok⟩⟩

end CutPath
end

/--
Cells obtained by cutting in tandem, matching one-sided rays,
or both directions when `both` is true.
-/
inductive Tandem (both : Bool) (F G : Frame S) : Set F.M → Set G.M → Prop
  | univ : Tandem both F G univ univ
  | cut
    {U V} (h : Tandem both F G U V)
    {x y b} (lx : IsCut U x b) (ly : IsCut V y b) (e : F.site x = G.site y)
    (e' : both = true → F.site (-x) = G.site (-y))
    : Tandem both F G (U ∩ half x b) (V ∩ half y b)

namespace Tandem

variable {both : Bool} {F G : Frame S} {U : Set F.M} {V : Set G.M}

lemma symm (h : Tandem both F G U V) : Tandem both G F V U := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e e' ih => exact ih.cut hy hx e.symm (fun b => (e' b).symm)

lemma cell (h : Tandem both F G U V) : IsCell U := by
  cases h with
  | univ => exact .univ
  | cut _ hx => exact hx.left

lemma oneSided (h : Tandem both F G U V) : Tandem false F G U V := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e _ ih => exact ih.cut hx hy e (by simp)

lemma smul (h : Tandem both F G U V) {t : ℝ} (ht : 0 < t) :
    Tandem both F G (t • U) (t • V) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne', smul_set_univ₀ ht.ne']; exact .univ
  | cut _ hx hy e e' ih =>
    rw [smul_set_inter₀ ht.ne', smul_set_inter₀ ht.ne',
        half_smul _ _ ht, half_smul _ _ ht]
    exact ih.cut (hx.smul ht) (hy.smul ht) e e'

end Tandem

/-- Algebraic projection laws on regular cells. -/
structure Action (S : Scene) (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Projection to irregular cells can be set to zero; not constrained. -/
  e (F : Frame S) (U : Set F.M) : A →ₗ[K] A
  univ (F : Frame S) (a) : e F univ a = a
  cut (F : Frame S) {U : Set F.M} {x b} (h : IsCut U x b) (a)
    : e F (U ∩ half x b) a + e F (U ∩ half (-x) (-b)) a = e F U a
  inter (F : Frame S) {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (a)
    : e F U (e F V a) = e F (U ∩ V) a
  one (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∈ U) : e F U 1 = 1
  mul
    (F : Frame S)
    {U V W : Set F.M} (hU : IsCell U) (hV : IsCell V) (hW : IsCell W) (h : U + V ⊆ W)
    {a b} (ha : e F U a = a) (hb : e F V b = b)
    : e F W (a * b) = a * b
  cross
    {F G : Frame S} {U : Set F.M} {V : Set G.M} (h : Tandem false F G U V) {a} (ha : e F U a = a)
    : e G V a = a

namespace Action

variable
  {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A)
  (F : Frame S)
  {U V : Set F.M}

lemma idempotent (h : IsCell U) (a) : p.e F U (p.e F U a) = p.e F U a := by
  rw [p.inter F h h, inter_self]

/-- Both sides of a cut of the empty cell are empty. -/
lemma empty (a : A) : p.e F ∅ a = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F.M)
  have cut : IsCut ∅ x 0 := ⟨.empty, hx, by simp⟩
  simpa only [empty_inter, add_eq_left] using p.cut F cut a

lemma disjoint_range (hU : IsCell U) (hV : IsCell V)
    (h : Disjoint U V) {a : A} (ha : p.e F V a = a) :
    p.e F U a = 0 := by
  rw [← ha, p.inter F hU hV, disjoint_iff_inter_eq_empty.mp h, p.empty]

lemma one_zero (hU : IsCell U) (h0 : 0 ∉ U) : p.e F U 1 = 0 := by
  -- A fence with negative offset separates U from the origin.
  obtain ⟨s, path⟩ := CutPath.exists_of_cell hU
  obtain ⟨f, hf, hb⟩ := path.away h0
  have sub : U ⊆ f.side := fun q hq => (path.mem_iff q).mp hq f hf
  have origin : 0 ∈ f.flip.side := f.flip.zero_mem.mpr (neg_pos.mpr hb)
  have cell : IsCell f.flip.side := isCell_half _ (neg_ne_zero.mpr hb.ne)
  exact p.disjoint_range F hU cell (f.disjoint.mono_left sub) (p.one F cell origin)

lemma cross_eq {F G : Frame S} {U : Set F.M} {V : Set G.M}
    (h : Tandem true F G U V) (a) : p.e F U a = p.e G V a := by
  induction h with
  | univ => rw [p.univ, p.univ]
  | @cut U V h x y b hx hy e e' ih =>
    have left := h.oneSided.cut hx hy e (by simp)
    have right := h.oneSided.cut hx.flip hy.flip (e' rfl) (by simp)
    -- The right summand lies on the opposite side of the fence in G.
    let f : CutFence G.M := ⟨y, b, hy.dir⟩
    have disj : Disjoint (V ∩ f.side) (V ∩ f.flip.side) :=
      f.disjoint.mono inter_subset_right inter_subset_right
    have zero := p.disjoint_range G hy.left hy.flip.left disj
      (p.cross right (p.idempotent F hx.flip.left a))
    -- Project the decomposition in F onto the left side in G.
    have split := congrArg (p.e G (V ∩ half y b)) (p.cut F hx a)
    rw [map_add, p.cross left (p.idempotent F hx.left a), zero, add_zero] at split
    rwa [ih, p.inter G hy.left hy.cell, inter_eq_left.mpr inter_subset_left] at split

end Action
end OAI.NumberTheory.RankCircuits.Spectrum
