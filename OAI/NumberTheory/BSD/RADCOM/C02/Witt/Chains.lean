/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Layer

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

namespace Length

variable
  {p : Nat.Primes} {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
  {tight : Prop} {L U V : Submodule (Ainf p) M} {a b c : ℝ}
variable {N : Type*} [AddCommGroup N] [Module (Ainf p) N] {L' U' : Submodule (Ainf p) N}

namespace Chain

lemma le (h : Chain tight L U a) : L ≤ U := by
  induction h with
  | refl => exact le_rfl
  | step _ h ih => exact ih.trans h.le

lemma nonneg (h : Chain tight L U a) : 0 ≤ a := by
  induction h with
  | refl => exact le_rfl
  | step _ h ih => exact add_nonneg ih h.nonneg

lemma kills (h : Chain tight L U a) (hb : Attain p b) (hlt : a < b) : Kills L U b := by
  induction h generalizing b with
  | refl => exact fun _ hx => L.smul_mem _ hx
  | step g h ih =>
    exact Kills.add_limit g.nonneg h.nonneg (fun _ hc => ih hc) (fun _ hc => h.kills hc) hb hlt

lemma trans (h : Chain tight L U a) (g : Chain tight U V b) : Chain tight L V (a + b) := by
  induction g with
  | refl => rwa [add_zero]
  | step _ g ih => rw [← add_assoc]; exact ih.step g

lemma loose (h : Chain tight L U a) : Chain False L U a := by
  induction h with
  | refl => exact .refl
  | step _ h ih => exact ih.step h.loose

lemma fg_iff (h : Chain tight L U a) (ht : tight) : L.FG ↔ U.FG := by
  induction h with
  | refl => rfl
  | step _ h ih => exact ih.trans (h.fg_iff ht)

end Chain

lemma Layer.chain (h : Layer tight L U a) : Chain tight L U a := by
  simpa only [zero_add] using Chain.refl.step h

/-- A linear relation projecting onto both upper submodules. The two lower
submodules have the same preimage, so the relation identifies the subquotients. -/
structure Link (L U : Submodule (Ainf p) M) (L' U' : Submodule (Ainf p) N) where
  le : L ≤ U
  le' : L' ≤ U'
  rel : Submodule (Ainf p) (M × N)
  mem : ∀ ⦃z⦄, z ∈ rel → z.1 ∈ U
  mem' : ∀ ⦃z⦄, z ∈ rel → z.2 ∈ U'
  hit : ∀ ⦃x⦄, x ∈ U → ∃ y, (x, y) ∈ rel
  hit' : ∀ ⦃y⦄, y ∈ U' → ∃ x, (x, y) ∈ rel
  low : ∀ ⦃z⦄, z ∈ rel → (z.1 ∈ L ↔ z.2 ∈ L')

namespace Link

variable (l : Link L U L' U') {x z : M} {y w : N}

def symm : Link L' U' L U where
  le := l.le'
  le' := l.le
  rel := l.rel.comap (LinearEquiv.prodComm (Ainf p) N M).toLinearMap
  mem z h := l.mem' (z := z.swap) h
  mem' z h := l.mem (z := z.swap) h
  hit _ h := l.hit' h
  hit' _ h := l.hit h
  low z h := (l.low (z := z.swap) h).symm

include l

lemma gen (h : (x, y) ∈ l.rel) (g : (z, w) ∈ l.rel) (hz : Gen L x z) : Gen L' y w := by
  obtain ⟨r, hr⟩ := hz
  exact ⟨r, (l.low (l.rel.sub_mem g (l.rel.smul_mem r h))).mp hr⟩

lemma kills (hk : Kills L U a) : Kills L' U' a := by
  intro y hy
  obtain ⟨x,h⟩ := l.hit' hy
  exact (l.low (l.rel.smul_mem (theta p a) h)).mp (hk (l.mem h))

lemma layer (h : Layer tight L U a) : Layer tight L' U' a where
  le := l.le'
  total y hy w hw := by
    obtain ⟨x,r⟩ := l.hit' hy
    obtain ⟨z,s⟩ := l.hit' hw
    exact (h.total (l.mem r) (l.mem s)).imp (l.gen r s) (l.gen s r)
  nonneg := h.nonneg
  kills _ hb hlt := l.kills (h.kills hb hlt)
  lower _ hb hk := h.lower hb (l.symm.kills hk)
  strict ht := by
    obtain ⟨ha,x,hx⟩ := h.basic ht
    obtain ⟨y,r⟩ := l.hit hx.mem
    refine ⟨ha,y,l.mem' r, ?_, fun c => (l.low (l.rel.smul_mem c r)).symm.trans (hx.ann c)⟩
    intro w hw
    obtain ⟨z,s⟩ := l.hit' hw
    exact l.gen r s (hx.gen (l.mem s))

lemma eq (h : L = U) : L' = U' := by
  apply le_antisymm l.le'
  subst U
  intro y hy
  obtain ⟨x,r⟩ := l.hit' hy
  exact (l.low r).mp (l.mem r)

/-- Lift a cut by restricting the relation over V and projecting to the other factor. -/
lemma cut (h₁ : L ≤ V) (h₂ : V ≤ U) :
    ∃ V', Nonempty (Link L V L' V') ∧ Nonempty (Link V U V' U') := by
  let R := l.rel ⊓ V.comap (LinearMap.fst (Ainf p) M N)
  let V' := R.map (LinearMap.snd (Ainf p) M N)
  have lo : L' ≤ V' := by
    intro y hy
    obtain ⟨x, r⟩ := l.hit' (l.le' hy)
    exact ⟨(x, y), ⟨r, h₁ ((l.low r).mpr hy)⟩, rfl⟩
  have hi : V' ≤ U' := Submodule.map_le_iff_le_comap.mpr fun _ r => l.mem' r.1
  refine ⟨V', ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { le := h₁
        le' := lo
        rel := R
        mem := fun _ r => r.2
        mem' := fun z r => ⟨z, r, rfl⟩
        hit := fun _ hx => (l.hit (h₂ hx)).imp fun _ r => ⟨r, hx⟩
        hit' := by
          rintro _ ⟨⟨x, y⟩, r, rfl⟩
          exact ⟨x, r⟩
        low := fun _ r => l.low r.1 }
  · refine { l with le := h₂, le' := hi, low := ?_ }
    intro z r
    refine ⟨fun hx => ⟨z, ⟨r, hx⟩, rfl⟩, ?_⟩
    -- Two lifts of the same second coordinate differ in the first by an element of L.
    rintro ⟨w, hw, he⟩
    have hzero : z.2 - w.2 ∈ L' := by
      change w.2 = z.2 at he
      rw [he, sub_self]
      exact L'.zero_mem
    exact mem_of_sub (h₁ ((l.low (l.rel.sub_mem r hw.1)).mpr hzero)) hw.2

lemma chain (h : Chain tight L U a) : Chain tight L' U' a := by
  induction h generalizing L' U' with
  | refl => rw [l.eq rfl]; exact .refl
  | step g h ih =>
    obtain ⟨_,⟨l₁⟩,⟨l₂⟩⟩ := l.cut g.le h.le
    exact (ih l₁).step (l₂.layer h)

end Link

namespace Link

/-- Linear map inducing an isomorphism. -/
@[no_expose]
def linear
    (f : M →ₗ[Ainf p] N)
    (hl : L ≤ U) (hl' : L' ≤ U') (hinto : ∀ ⦃x⦄, x ∈ U → f x ∈ U')
    (hker : ∀ ⦃x⦄, x ∈ U → (x ∈ L ↔ f x ∈ L')) (honto : ∀ ⦃y⦄, y ∈ U' → ∃ x ∈ U, y - f x ∈ L')
    : Link L U L' U' where
  le := hl
  le' := hl'
  rel := U.comap (LinearMap.fst (Ainf p) M N) ⊓
    L'.comap (LinearMap.snd (Ainf p) M N - f.comp (LinearMap.fst (Ainf p) M N))
  mem _ r := r.1
  mem' z r := by
    have h : z.2 - f z.1 ∈ L' := r.2
    exact mem_of_sub (hl' h) (hinto r.1)
  hit x hx := ⟨f x, hx, show f x - f x ∈ L' by simp⟩
  hit' _ hy := honto hy
  low z r := by
    have h : z.2 - f z.1 ∈ L' := r.2
    rw [hker (x := z.1) r.1]
    exact ⟨mem_of_sub h, mem_of_sub (by simpa only [neg_sub] using L'.neg_mem h)⟩

@[no_expose]
def image (f : M →ₗ[Ainf p] N) (U : Submodule (Ainf p) M) (L' : Submodule (Ainf p) N)
    : Link (U ⊓ L'.comap f) U L' (L' ⊔ U.map f) := by
  refine linear f inf_le_left le_sup_left
    (fun x hx => Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
    (fun x hx => by rw [Submodule.mem_inf, Submodule.mem_comap, and_iff_right hx])
    ?_
  intro y hy
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hw
  exact ⟨x, hx, by rwa [add_sub_cancel_right]⟩

@[no_expose]
def swap (U V : Submodule (Ainf p) M) : Link (U ⊓ V) U V (V ⊔ U) := by
  simpa only [Submodule.map_id, Submodule.comap_id] using image LinearMap.id U V

end Link

namespace Chain

/-- Cut the chain through V, f.g. in tight mode. This is a Schreier refinement
argument with the extra f.g. check handled by descending along a layer. -/
lemma cut (h : Chain tight L U a) (hle : V ≤ U) (hfg : tight → V.FG) :
    ∃ b c, Chain tight L (L ⊔ V) b ∧ Chain tight (L ⊔ V) U c ∧ b + c = a := by
  induction h generalizing V with
  | refl =>
      rw [sup_eq_left.mpr hle]
      exact ⟨0,0,.refl,.refl,add_zero _⟩
  | @step W U d e g h ih =>
      -- Cut upper layer; descending through first piece preserves f.g.
      obtain ⟨b,c,hb,hc,hbc⟩ := h.cut hle hfg
      have hfg' : tight → (V ⊓ W).FG := fun ht =>
        (((Link.swap V W).symm.layer hb).fg_iff ht).mpr (hfg ht)
      obtain ⟨i,j,hi,hj,hij⟩ := ih inf_le_right hfg'
      rw [← sup_inf_assoc_of_le V g.le] at hi hj
      -- Two transpositions
      have eq : W ⊔ (L ⊔ V) = W ⊔ V := by rw [← sup_assoc, sup_eq_left.mpr g.le]
      rw [← eq] at hb hc
      have lo := hi.step ((Link.swap _ W).symm.layer hb)
      rw [inf_comm] at hj
      have up := (Link.swap W _).chain hj
      rw [sup_comm] at hc
      exact ⟨_,_,lo, up.step hc, by rw [add_add_add_comm, hij, hbc]⟩

lemma loose_cut (h : Chain False L U a) (hl : L ≤ V) (hu : V ≤ U) :
    ∃ b c, Chain False L V b ∧ Chain False V U c ∧ b + c = a := by
  simpa only [sup_eq_right.mpr hl] using h.cut hu False.elim

/-- Compare weights by cutting the second chain at the last step of the first.
Every scalar that kills the upper piece also kills the last layer. -/
lemma weight_le (h : Chain tight L U a) (g : Chain False L U b) : a ≤ b := by
  induction h generalizing b with
  | refl => exact g.nonneg
  | step h i ih =>
    obtain ⟨_, _, lower, upper, sum⟩ := g.loose_cut h.le i.le
    rw [← sum]
    exact add_le_add (ih lower) (i.upper upper.nonneg fun _ hd => upper.kills hd)

lemma unique {t : Prop} (h : Chain tight L U a) (g : Chain t L U b) : a = b :=
  le_antisymm (h.weight_le g.loose) (g.weight_le h.loose)

end Chain

end Length
end OAI.NumberTheory.BSD.RADCOM.Witt
