/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Grove
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Core

/-!
# Product of seeds

Take a seed on each singleton layout (in core coordinates), and
form their product on any layout. Product is well-defined because
our operations are commutative, associative and unital up to canonical
layout identification. We prove uniqueness by passing to a quotient
commutative monoid of such solutions on labeled layouts. Then any
recursive product maps to an ordinary finite product, and a faithful
labeling makes this mapping injective.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Mark Layout
variable {F : Frame} {τ : Type}
local notation "𝓡" => Mark.frame F τ
open Exp
variable [Copies F] {D : τ → Slots}


namespace Harvest
variable {L M N : Layout τ}

section gates
variable (F D)

lemma gate_refl :
    swing F D (Hom.refl L) = (𝓡).id _ := by
  apply equal; simp [mark_simp, swing, nursery]
  intro ω i; rw [swing_eval]; rfl

lemma gate_trans (h : Hom L M) (k : Hom M N) :
    swing F D (h.trans k) = swing F D h ≫ᵍ swing F D k := by
  apply equal; simp [mark_simp, swing, nursery]
  intro ω i; rw [swing_eval, swing_eval, swing_eval]; simp [carry]

lemma gate_append {L' M'} (h : Hom L L') (k : Hom M M') :
    merge F D L M ≫ᵍ swing F D (h.append k) =
      swing F D h ⊠ᵍ swing F D k ≫ᵍ merge F D L' M' := by
  apply equal; simp [mark_simp, swing, merge, nursery]
  intro ω i j; rw [join_eval, swing_eval, swing_eval, swing_eval, join_eval]; simp [carry]

lemma gate_swap :
    merge F D L M ≫ᵍ swing F D (.swap L M) =
      (𝓡).swap _ _ ≫ᵍ merge F D M L := by
  apply equal; simp [mark_simp, swing, merge, nursery]
  intro ω i j; rw [join_eval, swing_eval, join_eval]; simp [carry]

lemma gate_assoc :
    merge F D L M ⊠ᵍ (𝓡).id _ ≫ᵍ merge F D _ N ≫ᵍ swing F D (.assoc L M N) =
      (𝓡).assoc _ _ _ ≫ᵍ (𝓡).id _ ⊠ᵍ merge F D M N ≫ᵍ merge F D L _ := by
  apply equal; simp [mark_simp, swing, merge, nursery]
  intro ω i j k; rw [join_eval, join_eval, swing_eval, join_eval, join_eval]; simp [carry]

lemma gate_right [Full F] :
    merge F D L empty ≫ᵍ swing F D (.right L) =
      (𝓡).id _ ⊠ᵍ nurseryUnit F D ≫ᵍ (𝓡).unitor _ := by
  apply equal; simp [mark_simp, swing, merge, nursery, nurseryUnit]
  intro ω i j; rw [join_eval, swing_eval]; rfl

end gates

open C02 Web

variable {σ : Type 1} {S : Signals F} {r : σ → Meter S τ}

abbrev Bed (r : σ → Meter S τ) (D : τ → Slots) (L : Layout τ) :=
  Family r (nursery F D L)

def twist (h : Hom L M) (x : Bed r D L) : Bed r D M :=
  fun a => swing F D h ▷ᵍ x a

def join (x : Bed r D L) (y : Bed r D M) : Bed r D (L ++ₗ M) :=
  fun a => merge F D L M ▷ᵍ (x a ⊗ᵍ y a)

lemma twist_refl (x : Bed r D L) : twist (.refl L) x = x := by
  funext a
  rw [twist, gate_refl, act_id]

lemma twist_trans (x : Bed r D L) (h : Hom L M) (k : Hom M N) :
    twist (h.trans k) x = twist k (twist h x) := by
  funext a
  rw [twist, gate_trans, act_seq]
  rfl

lemma join_twist (x : Bed r D L) (y : Bed r D M)
    {L' M'} (h : Hom L L') (k : Hom M M') :
    twist (h.append k) (join x y) = join (twist h x) (twist k y) := by
  funext a
  rw [twist, join, ← act_seq, gate_append, act_seq, act_par]
  rfl

lemma join_swap (x : Bed r D L) (y : Bed r D M) :
    twist (.swap L M) (join x y) = join y x := by
  funext a
  rw [twist, join, ← act_seq, gate_swap, act_seq, act_swap]
  rfl

lemma join_assoc (x : Bed r D L) (y : Bed r D M) (z : Bed r D N) :
    twist (.assoc L M N) (join (join x y) z) = join x (join y z) := by
  funext a
  have h := congrArg (fun g => g ▷ᵍ ((x a ⊗ᵍ y a) ⊗ᵍ z a))
    (gate_assoc (L := L) (M := M) (N := N) F D)
  rw [act_seq, act_seq, act_par, act_id, act_seq, act_seq, act_assoc, act_par, act_id] at h
  exact h

lemma join_right [Full F] (x : Bed r D L) :
    twist (.right L) (join x 0) = x := by
  funext a
  rw [twist, join, ← act_seq, gate_right, act_seq, act_par, act_id, Pi.zero_apply, act_zero,
    act_unitor]

structure Tile (r : σ → Meter S τ) (D : τ → Slots) (ι : Type) where
  L : Layout τ
  lab : L.idx → ι
  x : Bed r D L

variable {ι : Type}

namespace Tile
variable {p q u : Tile r D ι}

def Equ (p q : Tile r D ι) : Prop :=
  ∃ h : Hom p.L q.L, (∀ i, q.lab (h.e i) = p.lab i) ∧ twist h p.x = q.x

lemma Equ.refl (p : Tile r D ι) : Equ p p :=
  ⟨.refl _, fun _ => rfl, twist_refl _⟩

lemma Equ.symm (e : Equ p q) : Equ q p := by
  obtain ⟨h,f,g⟩ := e
  refine ⟨h.symm, fun j => ?_, ?_⟩
  · simp [← f]
  · rw [← g, ← twist_trans, Hom.trans_symm, twist_refl]

lemma Equ.trans (e : Equ p q) (e' : Equ q u) : Equ p u := by
  obtain ⟨h,f,g⟩ := e
  obtain ⟨k,f',g'⟩ := e'
  refine ⟨h.trans k, fun _ => (f' _).trans (f _), ?_⟩
  rw [twist_trans, g, g']

instance : Setoid (Tile r D ι) :=
  ⟨Equ,Equ.refl,Equ.symm,Equ.trans⟩

def mul (p q : Tile r D ι) : Tile r D ι :=
  ⟨p.L ++ₗ q.L, Sum.elim p.lab q.lab, join p.x q.x⟩

def one : Tile r D ι :=
  ⟨empty, Empty.elim, 0⟩

lemma mul_congr {v : Tile r D ι} (e : Equ p q) (e' : Equ u v) :
    Equ (p.mul u) (q.mul v) := by
  obtain ⟨h,f,g⟩ := e
  obtain ⟨k,f',g'⟩ := e'
  refine ⟨h.append k, ?_, ?_⟩
  · rintro (i|j); exact f i; exact f' j
  · change twist _ (join p.x u.x) = join q.x v.x
    rw [join_twist, g, g']

lemma comm (p q : Tile r D ι) : Equ (p.mul q) (q.mul p) :=
  ⟨.swap p.L q.L, by rintro (_|_) <;> rfl, join_swap ..⟩

lemma assoc (p q u : Tile r D ι) : Equ ((p.mul q).mul u) (p.mul (q.mul u)) :=
  ⟨.assoc p.L q.L u.L, by rintro ((_|_)|_) <;> rfl, join_assoc ..⟩

lemma right [Full F] (p : Tile r D ι) : Equ (p.mul one) p :=
  ⟨.right p.L, (by rintro (_|x); rfl; cases x), join_right _⟩

end Tile

/-- Monoid of tiles modulo identification. -/
@[instance_reducible] def Patch (r : σ → Meter S τ) (D : τ → Slots) (ι : Type) :=
  Quotient (inferInstance : Setoid (Tile r D ι))

variable [Full F]

instance : CommMonoid (Patch r D ι) where
  mul := Quotient.map₂ Tile.mul (fun _ _ h _ _ j => Tile.mul_congr h j)
  one := Quotient.mk' Tile.one
  mul_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | _ x y z => exact Quotient.sound (Tile.assoc x y z)
  mul_comm x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ x y => exact Quotient.sound (Tile.comm x y)
  one_mul x := by
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound ((Tile.comm _ x).trans (Tile.right x))
  mul_one x := by
    induction x using Quotient.inductionOn with
    | _ x => exact Quotient.sound (Tile.right x)

omit [Full F] in
def patch (x : Bed r D L) (f : L.idx → ι) : Patch r D ι :=
  Quotient.mk' (Tile.mk L f x)

omit [Full F] in
lemma patch_inj {x y : Bed r D L} (h : patch x id = patch y id) : x = y := by
  obtain ⟨h,a,b⟩ := Quotient.exact h
  have e : h = Hom.refl L := Hom.ext _ _ a
  subst h; change twist (.refl L) x = y at b
  rwa [twist_refl] at b

lemma patch_empty (f : (empty (τ := τ)).idx → ι) :
    patch (0 : Bed r D empty) f = 1 := by
  have h : f = Empty.elim := funext fun i => Empty.elim i
  subst f; rfl

lemma patch_join (x : Bed r D L) (y : Bed r D M) (f : (L ++ₗ M).idx → ι) :
    patch (join x y) f =
      patch x (fun i => f (.inl i)) * patch y (fun i => f (.inr i)) := by
  let z : (L ++ₗ M).idx → ι := Sum.elim (fun i => f (.inl i)) (fun i => f (.inr i))
  have h : f = z := funext (by rintro (_|_) <;> rfl)
  exact congrArg (patch (join x y)) h

omit [Full F] in
lemma patch_twist (x : Bed r D L) (h : Hom L M) (f : M.idx → ι) :
    patch (twist h x) f = patch x (fun i => f (h.e i)) :=
  Eq.symm (Quotient.sound ⟨h, fun _ => rfl, rfl⟩)

/-- Grow a fixed, capped family together with its product formula.
Labeling every factor by its own index recovers the family uniquely. -/
lemma product_exists (k : Fixed r) (seed : ∀ t, Bed r D (.one t))
    (hf : ∀ t, k.has (seed t)) (hc : ∀ t a, Capped (seed t a)) (L : Layout τ) :
    ∃ x : Bed r D L, k.has x ∧ (∀ a, Capped (x a)) ∧
      ∀ {ι : Type} (f : L.idx → ι),
        patch x f = ∏ i : L.idx, patch (seed (L.tag i)) (fun _ => f i) := by
  classical
  generalize he : Fintype.card L.idx = n
  induction n generalizing L with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp he
    let h : Hom empty L := ⟨Equiv.equivOfIsEmpty .., fun i => Empty.elim i⟩
    have fx : k.has (0 : Bed r D empty) := k.origin _ ⟨_,⟨F.id _⟩⟩
    refine ⟨twist h 0, k.act (swing F D h) fx, fun _ => capped_zero.gact _, ?_⟩
    intro ι f
    rw [patch_twist, patch_empty]; simp
  | succ n ih =>
    let q : Unit ⊕ Fin n ≃ L.idx := Fintype.equivOfCardEq (by simp [he, Nat.add_comm])
    let M : Layout τ := ⟨Fin n, fun i => L.tag (q (.inr i))⟩
    let t := L.tag (q (.inl ()))
    let h : Hom (.one t ++ₗ M) L := ⟨q, by rintro (_|_) <;> rfl⟩
    obtain ⟨x,fx,cx,px⟩ := ih M (show Fintype.card (Fin n) = n by simp)
    have fy : k.has (join (seed t) x) := k.act (merge F D _ _) (k.ten (hf t) fx)
    refine ⟨twist h (join (seed t) x), k.act (swing F D h) fy, fun a => ?_, ?_⟩
    · exact (((hc t a).gten (cx a)).gact _).gact _
    · intro ι f
      rw [patch_twist, patch_join, px, ← Equiv.prod_comp h.e]
      rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]

lemma grow (k : Fixed r) (seed : ∀ t, Bed r D (.one t))
    (hf : ∀ t, k.has (seed t)) (hc : ∀ t a, Capped (seed t a)) :
    ∃ g : Grove r D, (∀ L, k.has (g.y L)) ∧ ∀ t, g.y (.one t) = seed t := by
  choose y fixed capped formula using product_exists k seed hf hc
  let g : Grove r D := {
    y := y
    capped := capped
    empty a := congrFun (show y .empty = 0 by
      apply patch_inj
      rw [formula, patch_empty]; simp) a
    twist {L M} h a := congrFun (show twist h (y L) = y M by
      apply patch_inj
      rw [patch_twist, formula, formula]
      exact Fintype.prod_equiv h.e _ _ (fun i => by rw [h.tag_map])) a
    join L M a := congrFun (show join (y L) (y M) = y (L ++ₗ M) by
      apply patch_inj
      rw [patch_join, formula, formula, formula, Fintype.prod_sum_type]
      rfl) a }
  refine ⟨g, fixed, fun t => patch_inj ?_⟩
  change patch (y (.one t)) id = _
  rw [formula, Fintype.prod_unique]

def leafGate (F : Frame) [Copies F] [Full F] (D : τ → Slots) (t : τ) :
    nursery F D (.one t) ⟶ᵍ leaf F D t :=
  (rowOnly (unitLeft _) (.one t))⁻¹ᵍ ≫ᵍ fit (twig F D t)

lemma twig_apex (g : Grove r D) (t : τ) (a : σ) :
    g.apex (twig F D t) a = leafGate F D t ▷ᵍ g.y (.one t) a := by
  rw [leafGate, act_seq]
  refine congrArg ((r a).W.act (fit (twig F D t))) ?_
  exact ((inv_act_eq_iff _ _ _).mpr (paste_unit (g.y (.one t) a)).symm).symm

end Harvest

open Harvest

public theorem provideCombining : Combining where
  combine := by
    intro F _ _ _ _ _ r k D seed hf hc
    let s := fun t a => (leafGate F D t)⁻¹ᵍ ▷ᵍ seed t a
    obtain ⟨g,hg,hy⟩ := grow k s (fun t => k.act _ (hf t)) (fun t a => (hc t a).gact _)
    refine ⟨g,hg,fun t => funext fun a => (twig_apex g t a).trans ?_⟩
    rw [hy]
    exact Web.act_inv ..

end OAI.NumberTheory.BSD.RADCOM.Enlarge
