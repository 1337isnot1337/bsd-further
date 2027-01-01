/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPlus

/-!
# Rank-nullity from projections and weak pullbacks from faithful rank

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Seed
universe u v w
variable
  {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  (s : Seed P Cut)
variable {A B C : O}

section Dimension

variable {M : Type*} [AddCancelCommMonoid M] (d : ∀ {A}, Cut A → M)

/-- Rank-nullity tested only on the two projections of each biproduct. -/
def ProjectionNullity : Prop :=
  (∀ A B z, d (s.map (P.fst A B) z) + d (z ⊓ s.comap (P.fst A B) ⊥) = d z) ∧
  (∀ A B z, d (s.map (P.snd A B) z) + d (z ⊓ s.comap (P.snd A B) ⊥) = d z)

theorem bot_of_projections (h : s.ProjectionNullity d) (A : O) : d (⊥ : Cut A) = 0 := by
  have e := h.1 A A ⊥
  rw [map_bot, bot_inf_eq] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

/-- Each projection restricts to an isomorphism on its own axis. -/
theorem axes_of_projections (h : s.ProjectionNullity d) (x : Cut A) (y : Cut B) :
    d (s.map (P.inl A B) x) = d x ∧ d (s.map (P.inr A B) y) = d y := by
  have origin : s.box (⊥ : Cut A) (⊥ : Cut B) = ⊥ := by
    simp [box_eq]
  constructor
  · have e := h.1 A B (s.box x ⊥)
    dsimp only at e
    rw [map_fst_box, comap_fst, ← box_inf, inf_bot_eq, bot_inf_eq, origin,
      s.bot_of_projections d h, add_zero, box_eq, map_bot, sup_bot_eq] at e
    exact e.symm
  · have right : s.comap (P.snd A B) ⊥ = s.box ⊤ ⊥ := by
      simp [box]
    have e := h.2 A B (s.box ⊥ y)
    dsimp only at e
    rw [map_snd_box, right, ← box_inf, bot_inf_eq, inf_bot_eq, origin,
      s.bot_of_projections d h, add_zero, box_eq, map_bot, bot_sup_eq] at e
    exact e.symm

/-- Compute the dimension of the relation `a ∈ x, f(a) - b ∈ y` along both axes. -/
theorem two_cut_of_projections (h : s.ProjectionNullity d) (f : Hom A B)
    (x : Cut A) (y : Cut B) :
    d x + d y = d (s.map f x ⊔ y) + d (x ⊓ s.comap f y) := by
  let p := P.fst A B
  let q := P.snd A B
  let k := P.comp f p - q
  let r := s.comap p x ⊓ s.comap k y
  have first_le : s.map p r ≤ x := (s.gc p r x).mpr inf_le_left
  have diff_le : s.map k r ≤ y := (s.gc k r y).mpr inf_le_right
  have second_bound (z) : s.map q z ≤ s.map f (s.map p z) ⊔ s.map k z := by
    simpa only [k, sub_sub_cancel, map_comp] using s.map_sub (P.comp f p) k z

  -- The graph over x lies in the relation and projects onto x and f(x).
  let g := P.pair (P.id A) f
  have graph : s.map g x ≤ r := by
    unfold r
    rw [le_inf_iff, ← s.gc, ← s.gc]
    simp [k, p, q, g, ← map_comp, P.sub_comp, P.comp_assoc]
  have first : s.map p r = x := by
    apply le_antisymm first_le
    simpa [p, g, ← map_comp] using s.monotone_map p graph

  -- Setting a = 0 leaves exactly the right axis over y.
  have vertical : s.box (⊥ : Cut A) y ≤ r := by
    apply le_inf
    · rw [← s.gc, map_fst_box]
      exact bot_le
    · rw [← s.gc]
      apply (s.map_sub (P.comp f p) q _).trans
      simp [map_comp, p, q]
  have first_kernel : r ⊓ s.comap p ⊥ = s.box ⊥ y := by
    apply le_antisymm
    · rw [le_box]
      have zero : s.map p (r ⊓ s.comap p ⊥) = ⊥ := bot_unique ((s.gc ..).mpr inf_le_right)
      refine ⟨zero.le, (second_bound _).trans ?_⟩
      rw [zero, map_bot, bot_sup_eq]
      exact (s.monotone_map k inf_le_left).trans diff_le
    · exact le_inf vertical ((s.gc ..).mp (s.map_fst_box _ _).le)
  have second : s.map q r = s.map f x ⊔ y := by
    apply le_antisymm
    · exact (second_bound r).trans (sup_le_sup (s.monotone_map f first_le) diff_le)
    · apply sup_le
      · simpa [q, g, ← map_comp] using s.monotone_map q graph
      · simpa [q] using s.monotone_map q vertical

  -- Setting b = 0 imposes the extra condition f(a) ∈ y on the left axis.
  have second_kernel : r ⊓ s.comap q ⊥ = s.box (x ⊓ s.comap f y) ⊥ := by
    apply le_antisymm
    · let z := r ⊓ s.comap q ⊥
      have zero : s.map q z = ⊥ := bot_unique ((s.gc ..).mpr inf_le_right)
      have image : s.map f (s.map p z) ≤ y := by
        have bound := s.map_add k q z
        rw [show k + q = P.comp f p from sub_add_cancel _ _, map_comp, zero, sup_bot_eq] at bound
        exact bound.trans ((s.monotone_map k inf_le_left).trans diff_le)
      rw [le_box]
      exact ⟨le_inf ((s.monotone_map p inf_le_left).trans first_le) ((s.gc ..).mp image), zero.le⟩
    · refine le_inf (le_inf ?_ ?_) ?_
      · rw [← s.gc, map_fst_box]
        exact inf_le_left
      · rw [← s.gc]
        apply (s.map_sub (P.comp f p) q _).trans
        rw [map_comp, map_fst_box, map_snd_box, sup_bot_eq, s.gc]
        exact inf_le_right
      · exact (s.gc ..).mp (s.map_snd_box _ _).le

  obtain ⟨left, right⟩ := s.axes_of_projections d h (x ⊓ s.comap f y) y
  calc
    d x + d y = d r := by
      have e := h.1 A B r
      dsimp only at e
      rw [first, first_kernel, box_eq, map_bot, bot_sup_eq, right] at e
      exact e
    _ = d (s.map f x ⊔ y) + d (x ⊓ s.comap f y) := by
      have e := h.2 A B r
      dsimp only at e
      rw [second, second_kernel, box_eq, map_bot, sup_bot_eq, left] at e
      exact e.symm

/-- Identity wires give modularity, and the bottom target gives rank-nullity. -/
theorem value_iff_projections :
    ((∀ {A} (x y : Cut A), d (x ⊓ y) + d (x ⊔ y) = d x + d y) ∧
     (∀ {A B} (f : Hom A B) (x : Cut A), d (s.map f x) + d (x ⊓ s.comap f ⊥) = d x)) ↔
    s.ProjectionNullity d := by
  constructor
  · exact fun h => ⟨fun A B => h.2 (P.fst A B), fun A B => h.2 (P.snd A B)⟩
  intro h
  constructor
  · intro A x y
    have preimage : s.comap (P.id A) y = y := by
      apply eq_of_forall_le_iff
      intro z
      rw [← s.gc, map_id]
    have e := s.two_cut_of_projections d h (P.id A) x y
    rw [map_id, preimage, add_comm (d (x ⊔ y))] at e
    exact e.symm
  · intro A B f x
    have e := s.two_cut_of_projections d h f x ⊥
    rw [s.bot_of_projections d h, add_zero, sup_bot_eq] at e
    exact e.symm

end Dimension

/--
Kernel excision criterion. If the image of one wire on the
kernel of a second already exhausts the image, the converse holds.
-/
def Excision : Prop :=
  ∀ ⦃A B C⦄ (f : Hom A B) (g : Hom A C) (u : Cut A),
    s.map f (u ⊓ s.comap g ⊥) = s.map f u → s.map g (u ⊓ s.comap f ⊥) = s.map g u

theorem Excision.weakPB {s : Seed P Cut} (h : s.Excision) : s.WeakPB := by
  intro A B C f g u v huv
  let k := P.copair f (-g)
  refine ⟨_, P.fst A B, P.snd A B, s.box u v ⊓ s.comap k ⊥, ?_, ?_, ?_⟩
  · have e : s.map k (s.box u v ⊓ s.comap (P.fst A B) ⊥) = s.map k (s.box u v) := by
      rw [comap_fst, ← box_inf]
      simp [k, huv]
    rw [h _ _ _ e, map_fst_box]
  · exact (s.monotone_map _ inf_le_left).trans_eq (s.map_snd_box u v)
  · have e : P.comp f (P.fst A B) - P.comp g (P.snd A B) = k := by
      simp [k, Preadd.copair, P.neg_comp, sub_eq_add_neg]
    rw [e, ← le_bot_iff, s.gc]
    exact inf_le_right

/--
A faithful dimension with rank-nullity implies kernel excision:
compute the dimension by peeling off the two images in either order.
-/
theorem excision_of_rank
    {M : Type*} [AddCancelCommMonoid M]
    (dim : ∀ {A}, Cut A → M) (strict : ∀ {A} {u v : Cut A}, u ≤ v → dim u = dim v → u = v)
    (rn : ∀ {A B} (f : Hom A B) (u), dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u)
    : s.Excision := by
  intro A B C f g u h
  apply strict (s.monotone_map g inf_le_left)
  let tail := dim (s.map f u) + dim (u ⊓ s.comap f ⊥ ⊓ s.comap g ⊥)
  apply add_right_cancel (b := tail)
  calc
    dim (s.map g (u ⊓ s.comap f ⊥)) + tail = dim u := by
      unfold tail
      rw [add_left_comm, rn, rn]
    _ = dim (s.map g u) + tail := by
      unfold tail
      rw [← h, inf_right_comm, rn, rn]

theorem weakPB_of_rank
    {M : Type*} [AddCancelCommMonoid M] [Preorder M]
    (dim : ∀ {A}, Cut A → M) (strict : ∀ A, StrictMono (@dim A))
    (rn : ∀ {A B} (f : Hom A B) (u), dim (s.map f u) + dim (u ⊓ s.comap f ⊥) = dim u)
    : s.WeakPB :=
  (s.excision_of_rank dim
    (fun h e => h.eq_or_lt.resolve_right (fun l => (strict _ l).ne e))
    rn).weakPB

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
