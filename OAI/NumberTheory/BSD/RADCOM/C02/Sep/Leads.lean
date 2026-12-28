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

lemma iso_power_band (I E J : Type) [Fintype I] [Fintype J] :
    ((band I E).power J).Iso (band (J → I) (J → E)) (.arrowProdEquivProdArrow ..) (.refl _) := by
  let e : (J → Σ _ : I, Unit) ≃ (Σ _ : J → I, Unit) :=
    { toFun := fun c => ⟨fun j => (c j).1, ()⟩
      invFun := fun c j => ⟨c.1 j, ()⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e, by simp [power, band, repeatOn, stack, outer],
    by simp [power, band, repeatOn, outer, stack, Fintype.prod_ite_zero, e, funext_iff]⟩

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

end

open Filter Real

lemma gain_band_swap :
    ∀ᶠ t : ℝ in atTop, ∀ (R : Type) [Fintype R] [Nonempty R], log (Nat.card R) = t →
      0.205 * f.h * √t ≤ f.gain (band R R) ((band R R).perm (.prodComm ..)) := by
  filter_upwards [f.cross_lower] with t ht R _ _ h
  rw [gain, w_band, sub_zero]
  exact (ht R (by simpa only [Nat.card_eq_fintype_card] using h)).trans
    (f.w_concat (full_band R R) _)

lemma gain_big_swap
    (E : Type) [Fintype E] [Nonempty E]
    (h : f.h * √(log (Fintype.card E)) = 0.5) :
    let u := band E E
    let v := u.perm (.prodComm E E)
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J], Fintype.card J = m →
      0.1025 * √m ≤ f.gain (u.power J) (v.power J) := by
  have hl : 0 < log (Fintype.card E) := by
    by_contra! hle
    rw [sqrt_eq_zero_of_nonpos hle, mul_zero] at h; norm_num at h
  intro u v
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hl).eventually f.gain_band_swap]
    with m hm J _ e
  let T := J → E
  have hu := iso_power_band E E J
  have hv : (v.power J).Iso ((band T T).perm (.prodComm T T)) (.arrowProdEquivProdArrow ..)
      (.refl _) := hu.perm ((Equiv.refl J).arrowCongr (.prodComm E E))
    (.prodComm T T) (e' := .arrowProdEquivProdArrow ..) (fun _ => rfl)
  rw [f.gain_iso hu hv]
  refine le_trans ?_ (hm T (by simp [T, Nat.card_eq_fintype_card, log_pow, e]))
  rw [sqrt_mul (by positivity)]
  apply le_of_eq
  linear_combination -0.205 * √m * h

end Sep.Fare

end OAI.NumberTheory.BSD.RADCOM
