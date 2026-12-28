/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Factors
import Mathlib.Combinatorics.Hall.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

namespace Bisect
variable {X : Type}

lemma self : ∀ x : B, x + x = 0 := by decide
lemma twice (x y : B) : x+y+y = x := by rw [add_assoc,self,add_zero]

section
def toggle (z : X → B) : Perm (X × B) where
  toFun x := (x.1, x.2 + z x.1)
  invFun x := (x.1, x.2 + z x.1)
  left_inv _ := Prod.ext rfl (twice ..)
  right_inv _ := Prod.ext rfl (twice ..)

theorem toggle_twice (z : X → B) (x) : toggle z (toggle z x) = x := (toggle z).left_inv _

variable [Fintype X]

/-- By Hall: can toggle before and after so as to preserve halves. -/
theorem pairing (p : Perm (X × B)) : ∃ l r : X → B, ∀ x, (toggle r (p (toggle l x))).2 = x.2 := by
  let U := (Finset.univ : Finset B)
  let near (x : X) := U.image fun b => (p (x, b)).1
  have hall (s : Finset X) : s.card ≤ (s.biUnion near).card := by
    have h : (s ×ˢ U).card ≤ (s.biUnion near ×ˢ U).card := by
      refine Finset.card_le_card_of_injOn p ?_ p.injective.injOn
      rintro ⟨x, b⟩ hb
      have hx := (Finset.mem_product.mp hb).1
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩
    simpa [U] using h
  obtain ⟨f, i, t⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' near).mp hall
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp i)
  choose l _ m using fun x => Finset.mem_image.mp (t x)
  let out x := p (x, l x)
  have fst (x) : (out x).1 = g x := m x
  let r (y) := (out (g.symm y)).2
  let core := (toggle l).trans (p.trans (toggle r))
  have first (x) : core (x, 0) = (g x, 0) := by
    change toggle r (p (x, 0 + l x)) = _
    rw [zero_add]
    change ((out x).1, (out x).2 + r (out x).1) = _
    simp [r, fst, self]
  refine ⟨l, r, ?_⟩
  -- The first half maps onto itself, so it is also its own preimage.
  have bit : ∀ a b : B, (a = 0 ↔ b = 0) → a = b := by decide
  change ∀ x, (core x).2 = x.2
  rintro ⟨x, b⟩
  apply bit _ b
  refine ⟨fun e => ?_, fun h => by rw [h, first]⟩
  have h : (x, b) = (g.symm (core (x, b)).1, 0) := by
    apply core.injective
    rw [first, apply_symm_apply]
    exact Prod.ext rfl e
  exact congrArg Prod.snd h
end

variable (P : X × B → Prop)

def whole (x : X) := ∀ b, P (x, b)

def mask (v : X → B) (x : X) := if whole P x then v x else 0

/-- Toggle masked to complete pairs. -/
def flap (v : X → B) : Perm (Subtype P) :=
  (toggle (mask P v)).subtypePerm (by
    rintro ⟨x, b⟩
    change P (x, b + mask P v x) ↔ _
    by_cases h : whole P x
    · exact iff_of_true (h _) (h _)
    simp [mask, h])

lemma sq (v) : flap P v * flap P v = 1 :=
  Equiv.ext fun _ => Subtype.ext (toggle_twice ..)

lemma add (v w) : flap P (v + w) = flap P v * flap P w := by
  refine Equiv.ext fun x => Subtype.ext (Prod.ext rfl ?_)
  change x.val.2 + mask P _ x.val.1 = x.val.2 + mask P w x.val.1 + mask P v x.val.1
  by_cases h : whole P x.val.1 <;> simp [mask,h]
  ac_rfl

def half (x : Subtype P) := x.val.2

variable [Finite X]

/-- Arrange that dummy stays put. -/
lemma route (gap : ∀ x y, ¬P x → ¬P y → x=y) (p : Perm (Subtype P)) :
    ∃ l r, Keeps (half P) (flap P r * (p * flap P l)) := by
  let := Fintype.ofFinite X
  let q := Perm.ofSubtype p
  obtain ⟨l,r,c⟩ := pairing q
  have edge (x) : (q x).2 + r (q x).1 = x.2 + l x.1 := by
    have h := c (toggle l x)
    rw [toggle_twice] at h
    exact h
  obtain ⟨b,h⟩ : ∃ b, ∀ x, ¬whole P x → l x = b ∧ r x = b := by
    by_cases all : ∀ x, P x
    · exact ⟨0,fun x hx => absurd (fun _ => all _) hx⟩
    obtain ⟨y,hy⟩ := not_forall.mp all
    refine ⟨l y.1, fun x hx => ?_⟩
    obtain ⟨d,hd⟩ := not_forall.mp hx
    have f := edge y
    rw [show q y = y from Perm.ofSubtype_apply_of_not_mem p hy] at f
    rw [show x = y.1 from congrArg Prod.fst (gap _ _ hd hy)]
    exact ⟨rfl, add_left_cancel f⟩

  -- Reverse the two colours globally when needed to leave the incomplete pair alone.
  let shift (z : X → B) (x) := z x + b
  have masked (z : X → B) (hz : ∀ x, ¬whole P x → z x = b) (x) :
      mask P (shift z) x = z x + b := by
    by_cases hx : whole P x
    · exact ite_eq_left hx
    rw [mask, ite_eq_right hx, hz x hx, self]
  refine ⟨shift l, shift r, fun x => ?_⟩
  let y := flap P (shift l) x
  change (p y).val.2 + mask P (shift r) (p y).val.1 = x.val.2
  rw [← show q y.val = (p y).val from Perm.ofSubtype_apply_coe p y,
    masked r (fun i hi => (h i hi).2), ← add_assoc, edge, add_assoc,
    ← masked l (fun i hi => (h i hi).1)]
  exact twice x.val.2 (mask P (shift l) x.val.1)

lemma card (b) : Nat.card (Bucket (half P) b) ≤ Nat.card X :=
  Nat.card_le_card_of_injective (fun x => x.val.val.1) fun x y e =>
    Subtype.ext (Subtype.ext (Prod.ext e (x.property.trans y.property.symm)))

variable {A : Type} [Finite A]

/-- Route the two buckets in parallel and share a single switch at depth one. -/
lemma step (gap : ∀ x y, ¬P x → ¬P y → x=y) {n : ℕ}
    (small : ∀ b (q : A → Perm (Bucket (half P) b)), Factors (2 * n - 1) q)
    (p : A → Perm (Subtype P)) :
    Factors (2 * (n+1) - 1) p := by
  choose l r g using fun a => route P gap (p a)
  let q a := flap P (r a) * (p a * flap P (l a))
  have mid : Factors (2 * n - 1) q :=
    (factors_bucket (half P) small q g).mono fun _ _ => trivial
  rw [show p = (fun a => flap P (r a) * q a * flap P (l a)) by
    funext a; dsimp [q]
    rw [← mul_assoc (flap P _), sq, one_mul, mul_assoc, sq, mul_one]]
  cases n with
  | zero =>
    -- The middle word is empty. Fuse the two switches on each pair.
    obtain ⟨f, _, _, hf⟩ := mid
    have empty (a) : q a = 1 := (hf a).symm.trans (word_zero _)
    simp_rw [empty, mul_one, ← add]
    exact Factors.toggle (flap P) (add P) (fun a => r a + l a)
  | succ n =>
    rw [show 2 * (n+1+1) - 1 = 1 + (2 * (n+1) - 1) + 1 by omega]
    exact ((Factors.toggle (flap P) (add P) r).mul mid).mul (Factors.toggle (flap P) (add P) l)

end Bisect

variable {A X : Type} [Finite A] [Finite X]

open Fintype in
/-- Beneš factorization with one central layer, also for incomplete input sets. -/
lemma factors {n : ℕ} (bound : Nat.card X ≤ 2^n) (p : A → Perm X) :
    Factors (2 * n - 1) p := by
  induction n generalizing X with
  | zero =>
    let := ofFinite X
    rw [Nat.card_eq_fintype_card,pow_zero] at bound
    exact Factors.nil fun _ => Equiv.ext fun _ => card_le_one_iff.mp bound _ _
  | succ n ih =>
    let := ofFinite X
    rw [Nat.card_eq_fintype_card,pow_succ] at bound
    let Y := Fin ((card X+1)/2)
    have size : card (Y × B) = ((card X+1)/2)*2 := by rw [card_prod,ZMod.card,card_fin]
    obtain ⟨e⟩ : Nonempty (X ↪ Y × B) :=
      Function.Embedding.nonempty_of_card_le (by omega)
    let P z := z ∈ Set.range e
    let u : X ≃ Subtype P := ofInjective e e.injective
    have one : card {z // ¬P z} ≤ 1 := by
      rw [card_subtype_compl, ← card_congr u]
      omega
    have gap : ∀ x y, ¬P x → ¬P y → x=y := fun x y hx hy =>
      congrArg Subtype.val (card_le_one_iff.mp one ⟨x,hx⟩ ⟨y,hy⟩)
    have by' : Nat.card Y ≤ 2^n := by rw [Nat.card_eq_fintype_card,card_fin]; omega
    have hb b := (Bisect.card P b).trans by'
    let φ := u.permCongrHom
    let q a := φ (p a)
    have f := Bisect.step P gap (n := n) (fun b => ih (hb b)) q

    rw [show p = (fun a => φ.symm (q a)) from
      funext fun a => (φ.symm_apply_apply _).symm]
    exact f.map φ.symm.toMonoidHom fun _ _ => trivial
