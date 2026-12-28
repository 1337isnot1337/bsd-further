/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter

/-!
# Pair tokens

A token labels two slots with a layer of a three-step pair filtration.
A bag of tokens can exhibit active slots: marked by middle-layer
tokens and otherwise untouched.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open scoped Classical

variable {C D J R S L : Type}

inductive Token (C : Type)
  /-- Special token denoting an empty interval. -/
  | empty
  | layer (p : Bool ↪ C) (k : Fin 3)

namespace Token

def lift (i : C ↪ J) : Token C → Token J
  | empty => empty
  | layer p k => layer (p.trans i) k

def uses : Token C → C → Prop
  | empty, _ => False
  | layer p _, x => x ∈ Set.range p

theorem lift_uses {i : C ↪ J} {t : Token C} {z} (h : (lift i t).uses z)
    : ∃ x, t.uses x ∧ i x = z := by
  cases t with
  | empty => exact h.elim
  | layer p k =>
    obtain ⟨b, rfl⟩ := h
    exact ⟨p b, ⟨b, rfl⟩, rfl⟩

def mark (a : R × Bool ↪ C) (r : R) : Token C := layer ((Function.Embedding.sectR r Bool).trans a) 1

theorem lift_mark
    {a : R × Bool ↪ C} {b : S × Bool ↪ J} {r : R} {s : S} {i : C ↪ J}
    (h : ∀ x, b (s, x) = i (a (r, x)))
    : lift i (mark a r) = mark b s := by
  unfold mark
  rw [lift]
  congr 1
  exact DFunLike.ext _ _ fun x => (h x).symm

theorem of_rest (i : D ↪ C) (t : Token C) (h : ∀ x, ¬ t.uses (i x))
    : ∃ u, lift (Rest.emb i) u = t := by
  cases t with
  | empty => exact ⟨empty, rfl⟩
  | layer p k =>
    have hp (b) : p b ∉ Set.range i := by rintro ⟨x, hx⟩; exact h x ⟨b, hx.symm⟩
    exact
      ⟨layer ⟨fun b => ⟨p b, hp b⟩, fun _ _ he => p.injective (congrArg (Rest.emb i) he)⟩ k, rfl⟩

end Token

abbrev Bag (C : Type) := Finset (Token C)

namespace Bag
open Token

def lift (i : C ↪ J) (s : Bag C) : Bag J := s.image (Token.lift i)

/-- Active tokens occupy their slots exclusively. -/
structure Fits (s : Bag C) (a : R × Bool ↪ C) : Prop where
  mem (r) : mark a r ∈ s
  eq {r x t} : t ∈ s → t.uses (a (r, x)) → t = mark a r

def center (R : Type) [Fintype R] : Bag (R × Bool) := Finset.univ.image (mark (.refl _))

theorem lift_center [Fintype R] (a : R × Bool ↪ C)
    : lift a (center R) = Finset.univ.image (mark a) := by
  rw [lift, center, Finset.image_image]; rfl

theorem fits_center (R : Type) [Fintype R] : (center R).Fits (.refl _) where
  mem r := Finset.mem_image_of_mem _ (Finset.mem_univ r)
  eq := by
    intro r x t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    rintro ⟨b, hb⟩
    exact congrArg _ (congrArg Prod.fst hb)

theorem Fits.insert_empty {s : Bag C} {a : R × Bool ↪ C} (hs : s.Fits a)
    : Fits (insert Token.empty s) a where
  mem r := Finset.mem_insert_of_mem (hs.mem r)
  eq := by
    intro r x t ht hx
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hx.elim
    · exact hs.eq ht hx

theorem Fits.lift
    {s : Bag C} {a : R × Bool ↪ C} (hs : s.Fits a)
    (i : C ↪ J)
    {b : S × Bool ↪ J} (f : S → R) (h : ∀ r x, b (r, x) = i (a (f r, x)))
    : (lift i s).Fits b where
  mem r := Finset.mem_image.mpr ⟨_, hs.mem _, lift_mark (h r)⟩
  eq := by
    intro r x t ht hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    rw [h] at hx
    obtain ⟨y, hy, he⟩ := lift_uses hx
    cases i.injective he
    rw [hs.eq hu hy]
    exact lift_mark (h r)

theorem Fits.transport
    {s : Bag C} {a : R × Bool ↪ C} (hs : s.Fits a)
    (i : C ↪ J)
    {b : S × Bool ↪ J} (q : R ≃ S) (h : ∀ r x, b (q r, x) = i (a (r, x)))
    : (Bag.lift i s).Fits b :=
  hs.lift i q.symm (fun r x => by rw [← h, q.apply_symm_apply])

def join (e : C ⊕ D ≃ J) (s : Bag C) (t : Bag D) : Bag J :=
  lift (Function.Embedding.inl.trans e.toEmbedding) s
    ∪ lift (Function.Embedding.inr.trans e.toEmbedding) t

theorem Fits.join
    {s : Bag C} {t : Bag D} {a : R × Bool ↪ C} {b : S × Bool ↪ D} (hs : s.Fits a) (ht : t.Fits b)
    (e : C ⊕ D ≃ J)
    {c : L × Bool ↪ J} (q : R ⊕ S ≃ L) (hl : ∀ r x, c (q (.inl r), x) = e (.inl (a (r, x))))
    (hr : ∀ r x, c (q (.inr r), x) = e (.inr (b (r, x))))
    : (join e s t).Fits c := by
  constructor
  · intro l
    rw [Bag.join, Finset.mem_union, Bag.lift, Bag.lift]
    obtain ⟨r | r, rfl⟩ := q.surjective l
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hs.mem r, lift_mark (hl r)⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, ht.mem r, lift_mark (hr r)⟩)
  · intro l x z hz hx
    rcases Finset.mem_union.mp hz with h | h
    all_goals
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨y, hy, he⟩ := lift_uses hx
      obtain ⟨r | r, rfl⟩ := q.surjective l
    all_goals
      first | rw [hl] at he | rw [hr] at he
      cases e.injective he
    · rw [hs.eq hu hy]; exact lift_mark (hl r)
    · rw [ht.eq hu hy]; exact lift_mark (hr r)

theorem Fits.peel [Fintype R] {s : Bag C} {a : R × Bool ↪ C} (hs : s.Fits a)
    : ∃ v, Bag.join (Rest.split a) (center R) v = s := by
  let b := Finset.univ.image (mark a)
  have hb : b ⊆ s := Finset.image_subset_iff.mpr fun r _ => hs.mem r
  have hu : ↑(s \ b) ⊆ Set.range (Token.lift (Rest.emb a)) := by
    intro t ht
    obtain ⟨ht, h⟩ := Finset.mem_sdiff.mp ht
    apply of_rest
    rintro ⟨r, x⟩ hx
    apply h
    rw [hs.eq ht hx]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  obtain ⟨v, _, hv⟩ := Finset.subset_set_image_iff.mp (Set.image_univ ▸ hu)
  refine ⟨v, ?_⟩
  change Bag.lift a (center R) ∪ Bag.lift (Rest.emb a) v = s
  rw [lift_center, Bag.lift, hv, Finset.union_sdiff_of_subset hb]

open Function.Embedding in
theorem center_join
    [Fintype R] [Fintype S] [Fintype L]
    (q : R ⊕ S ≃ L) (e : (R × Bool) ⊕ (S × Bool) ≃ L × Bool)
    (hl : ∀ r x, e (.inl (r, x)) = (q (.inl r), x)) (hr : ∀ r x, e (.inr (r, x)) = (q (.inr r), x))
    : center L = join e (center R) (center S) := by
  have left (r : R) : mark (inl.trans e.toEmbedding) r = mark (.refl _) (q (.inl r)) :=
    lift_mark (a := .refl _) (i := inl.trans e.toEmbedding) (r := r) fun x => (hl r x).symm
  have right (r : S) : mark (inr.trans e.toEmbedding) r = mark (.refl _) (q (.inr r)) :=
    lift_mark (a := .refl _) (i := inr.trans e.toEmbedding) (r := r) fun x => (hr r x).symm
  rw [join, lift_center, lift_center, center]
  ext t
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, left, right]
  rw [← q.exists_congr_right, Sum.exists]

end Bag

end OAI.NumberTheory.BSD.RADCOM.C10
