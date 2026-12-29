/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.CrossLower

/-!
# Wire boxes

Basic isomorphisms; volume zero. Repetition of a box costs nothing.
Then transfer opposite power bounds
to these boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open scoped Classical

namespace QBox

variable {A B E F : Type}

/-- Bare wire to center. -/
@[instance_reducible]
def coreWire (A : Type) [Fintype A] : QBox A Unit where
  C := A
  s _ := 0
  col c a _ := if a = c then 1 else 0

/-- Bare wire to transverse. -/
@[instance_reducible]
def outer (E : Type) : QBox E E where
  C := Unit
  s _ := 0
  col _ a i := if a = i then 1 else 0

@[instance_reducible]
def repeatOn (x : QBox A E) (I : Type) [Fintype I] : QBox (I × A) E := stack I (fun _ => x)

/-- Simple bare wire on repeated rows. -/
@[instance_reducible]
def band (I E : Type) [Fintype I] : QBox (I × E) E := (outer E).repeatOn I

lemma full_coreWire (A : Type) [Fintype A] : (coreWire A).Full :=
  Lit.full fun a => ⟨_, (coreWire A).column a, (), fun _ => rfl⟩

lemma lit_outer (E : Type) : (outer E).Lit :=
  fun a => ⟨_, (outer E).column (), a, fun _ => rfl⟩

lemma full_outer (E : Type) [Finite E] : (outer E).Full := (lit_outer E).full

lemma iso_repeat (x : QBox A E) (I : Type) [Fintype I] :
    (x.repeatOn I).Iso ((coreWire I).prod x) (.refl _) (Equiv.uniqueProd E Unit).symm := by
  refine ⟨.sigmaEquivProd _ _, fun _ => (zero_add _).symm, ?_⟩
  simp [repeatOn, stack, coreWire, prod, Equiv.sigmaEquivProd]

lemma lit_band (I E : Type) [Fintype I] : (band I E).Lit := by
  rintro ⟨i, e⟩
  refine ⟨_, (band I E).column ⟨i, ()⟩, e, ?_⟩
  simp [band, repeatOn, outer, stack, ite_and]

lemma full_band (I E : Type) [Fintype I] [Finite E] : (band I E).Full := (lit_band I E).full

/-- At each power the background factors as one common outer wire. -/
def splitRows (I E B J : Type) :
    (J → I × E × B) ≃ ((J → I) × (J → E)) × (J → B) where
  toFun a := ((fun j => (a j).1, fun j => (a j).2.1), fun j => (a j).2.2)
  invFun a j := (a.1.1 j, a.1.2 j, a.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

lemma iso_power_band (I E B J : Type) [Fintype I] [Fintype J] :
    ((band I (E × B)).power J).Iso ((band (J → I) (J → E)).prod (outer (J → B)))
      (splitRows I E B J) (.arrowProdEquivProdArrow ..) := by
  let e : (J → Σ _ : I, Unit) ≃ (Σ _ : J → I, Unit) × Unit :=
    { toFun := fun c => (⟨fun j => (c j).1, ()⟩, ())
      invFun := fun c j => ⟨c.1.1 j, ()⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e, by simp [power, band, repeatOn, stack, outer, prod], ?_⟩
  intro c a i
  simp [power, band, repeatOn, outer, stack, prod, Fintype.prod_ite_zero, e, splitRows,
    funext_iff, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

lemma Iso.perm {A' B' : Type} {x : QBox A E} {y : QBox B F} {e i}
    (h : x.Iso y e i) (p : A ≃ A') (q : B ≃ B') {e' : A' ≃ B'} (hp : ∀ a, e' (p a) = q (e a)) :
    (x.perm p).Iso (y.perm q) e' i :=
  (((x.iso_perm p).symm.trans h).trans (y.iso_perm q)).congr
    (p.surjective.forall.mpr (by simp [hp])) (fun _ => rfl)

end QBox

namespace Sep.Fare
open QBox

variable (f : Fare)

lemma w_coreWire (A : Type) [Fintype A] :
    f.w (coreWire A) = 0 := by
  unfold w
  rw [← Price.vol_wire (R := A) f.price 1 0]
  refine Price.vol_iso _ _ (e := Equiv.prodUnique A Unit) ⟨?_, fun _ => rfl, ?_⟩
  · exact fun _ _ _ => and_iff_left (fun _ => rfl)
  · simp [plant, coreWire, Gen.wire, Matrix.one_apply]

lemma w_outer (E : Type) [Finite E] :
    f.w (outer E) = 0 := by
  unfold w
  rw [← Price.vol_wire (R := E) f.price 1 f.z]
  refine Price.vol_iso _ _ (e := Equiv.uniqueProd E Unit) ⟨?_, fun _ => rfl, ?_⟩
  · exact fun _ _ _ => and_iff_right (fun _ => rfl)
  · simp [plant, outer, Gen.wire, Matrix.one_apply]

variable {A E : Type} {x : QBox A E}

section
variable [Finite A] [Nonempty A] [Finite E]

lemma w_repeat (hx : x.Full) (I : Type) [Fintype I] [Nonempty I] :
    f.w (x.repeatOn I) = f.w x := by
  rw [f.w_iso (x.iso_repeat _), w_prod _ (full_coreWire _) hx, w_coreWire, zero_add]

lemma w_band (I E : Type) [Fintype I] [Nonempty I] [Finite E] [Nonempty E] :
    f.w (band I E) = 0 :=
  (f.w_repeat (full_outer _) _).trans (f.w_outer _)

/-- Tensoring both alternatives with a common factor adds its volume once. -/
lemma switch_prod {B F : Type} [Finite B] [Finite F] [Nonempty B]
    (p : A ≃ A) {x : QBox A E} {y : QBox B F} (hx : x.Full) (hy : y.Full) :
    f.w ((x.prod y).concat ((x.prod y).perm (p.prodCongr (.refl _)))) =
      f.w (x.concat (x.perm p)) + f.w y := by
  rw [← f.w_prod (hx.concat _) hy]
  exact f.w_iso ⟨(Equiv.sumProdDistrib ..).symm, by rintro (_ | _) <;> rfl,
    by rintro (_ | _) _ _ <;> rfl⟩ (e := .refl _) (g := .refl _)

end

open Filter Real

lemma gain_big_swap
    (E B : Type) [Fintype E] [Nonempty E] [Fintype B] [Nonempty B]
    (p : Equiv.Perm (E × E × B)) (hp : ∀ i j b, p (i, j, b) = (j, i, b))
    (h : f.h * √(log (Fintype.card E)) = 0.5) :
    let u := band E (E × B)
    let v := u.perm p
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J], Fintype.card J = m →
      0.1025 * √m ≤ f.w ((u.power J).concat (v.power J)) := by
  have hl : 0 < log (Fintype.card E) := by
    by_contra! hle
    rw [sqrt_eq_zero_of_nonpos hle, mul_zero] at h; norm_num at h
  intro u v
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually f.cross_lower]
    with m hm J _ e
  let T := J → E
  let q := (Equiv.prodComm T T).prodCongr (Equiv.refl (J → B))
  have hu := iso_power_band E E B J
  have hv : (v.power J).Iso (((band T T).prod (outer (J → B))).perm q)
      (splitRows E E B J) (.arrowProdEquivProdArrow ..) := by
    refine hu.perm ((Equiv.refl J).arrowCongr p) q (e' := splitRows E E B J) ?_
    intro a
    have e : ((Equiv.refl J).arrowCongr p) a =
        fun j => ((a j).2.1, (a j).1, (a j).2.2) := funext fun _ => hp ..
    rw [e]
    rfl
  rw [f.w_iso (hu.concat hv), f.switch_prod _ (full_band _ _) (full_outer _), w_outer, add_zero]
  refine le_trans ?_ (hm T (by simp [T, log_pow, e]))
  rw [sqrt_mul (by positivity)]
  apply le_of_eq
  linear_combination -0.205 * √m * h

end Sep.Fare

end OAI.NumberTheory.BSD.RADCOM
