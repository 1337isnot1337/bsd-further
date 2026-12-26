/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Rules
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! Lane spaces over F₂, dyadic packet combinatorics. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

/-- Binary vectors. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- High × low lane bits. -/
@[oom_inline]
abbrev Lane (h l : ℕ) := Vec h × Vec l

variable {k h l : ℕ}

@[simp] lemma card_vec : Fintype.card (Vec k) = 2 ^ k := by simp [Vec, ZMod.card]

lemma vec_sq (x : Vec k) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero _

lemma lane_sq (x : Lane h l) : x + x = 0 := Prod.ext (vec_sq _) (vec_sq _)

/-- Basis vector. -/
def Vec.e (i : Fin k) : Vec k := fun j => if i = j then 1 else 0

/-- Clear bits below `u`, i.e. project onto packet heads. -/
def top (u : ℕ) (x : Vec k) : Vec k := fun j ↦ if u ≤ j.val then x j else 0

variable (u : ℕ)

@[simp] lemma top_zero : top u (0 : Vec k) = 0 := by ext; simp [top]

lemma top_add (x y : Vec k) : top u (x + y) = top u x + top u y := by
  ext i; simp [top]; split <;> simp

@[simp] lemma top_full (x : Vec k) : top 0 x = x := by ext; simp [top]

lemma top_top {u v : ℕ} (h : u ≤ v) (x : Vec k) : top v (top u x) = top v x := by
  ext i; simp only [top]; split_ifs <;> first | rfl | omega

/-- Valid packet heads. -/
def heads (k u : ℕ) : Finset (Vec k) := {r | top u r = r}

/--
A packet at level `u ≤ k` consists of `2^u` indices varying in their first `u` bits;
indexed here by head `r` (empty if `r` invalid).
-/
def packet (u : ℕ) (r : Vec k) : Finset (Vec k) := {x | top u x = r}

variable {u : ℕ} {x r : Vec k}

@[simp] lemma mem_packet : x ∈ packet u r ↔ top u x = r := by simp [packet]

lemma mem_heads : r ∈ heads k u ↔ top u r = r := by simp [heads]

@[simp] lemma top_mem : top u x ∈ heads k u := mem_heads.mpr (top_top le_rfl _)

variable {A : Type} [AddCommMonoid A]

lemma sum_packets (u : ℕ) (f : Vec k → A) :
    ∑ r ∈ heads k u, ∑ x ∈ packet u r, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun _ _ => top_mem) _

lemma sum_packet_translate (x : Vec k) (f : Vec k → A) :
    ∑ y ∈ packet u (top u x), f y = ∑ z ∈ packet u 0, f (z + x) :=
  (sum_equiv (Equiv.addRight x) (fun z => by simp [top_add]) (fun _ _ => rfl)).symm

@[simp] lemma packet_zero : packet 0 x = {x} := by ext; simp

lemma bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

/-- The free coordinates of the zero packet are exactly the first `u` bits. -/
lemma card_zero_packet (h : u ≤ k) : (packet u (0 : Vec k)).card = 2 ^ u := by
  rw [← card_vec (k := u), ← card_univ]
  refine card_bij' (fun x _ i => x (Fin.castLE h i))
    (fun y _ i => if e : i.val < u then y ⟨i.val, e⟩ else 0)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro y _
    rw [mem_packet]
    ext i
    simp only [top, Pi.zero_apply]
    split_ifs <;> first | rfl | omega
  · intro x hx
    ext i
    split
    · rfl
    · rename_i e
      simpa [top, Nat.le_of_not_gt e] using (congrFun (mem_packet.mp hx) i).symm
  · intro y _
    ext i
    simp

lemma card_packet (h : u ≤ k) (hr : r ∈ heads k u) : (packet u r).card = 2 ^ u := by
  simpa [mem_heads.mp hr, card_zero_packet h] using
    sum_packet_translate (u := u) r (fun _ => 1 : _ → ℕ)

lemma card_heads (h : u ≤ k) : (heads k u).card * 2 ^ u = 2 ^ k := calc
  _ = ∑ _ ∈ heads k u, 2 ^ u := by rw [sum_const, smul_eq_mul]
  _ = _ := by
    simpa using (show
      (∑ _ ∈ heads k u, (2 ^ u : ℕ)) = ∑ _ : Vec k, 1 by
        rw [← sum_packets u]
        exact sum_congr rfl fun x hx => by simp [card_packet h hx])

/-- Split off `k` pack bits by a linear change preserving the low subspace pointwise. -/
structure Mix (n h k l : ℕ) where
  get : Lane h l × Vec k ≃+ Lane n l
  stripe (s : Vec l) : get ((0, s), 0) = (0, s)

lemma Mix.nonempty {n : ℕ} (eq : n = h + k) : Nonempty (Mix n h k l) := by
  subst n
  let e : Fin (h + k) ≃ Fin h ⊕ Fin k := Fintype.equivOfCardEq (by simp)
  let a : Vec (h + k) ≃+ Vec h × Vec k :=
    { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow ..)
      map_add' := fun _ _ => rfl }
  let b : Lane h l × Vec k ≃+ (Vec h × Vec k) × Vec l :=
    { toFun := fun ((i, j), s) => ((i, s), j)
      invFun := fun ((i, j), s) => ((i, s), j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b.trans (a.symm.prodCongr (AddEquiv.refl _)), fun s => ?_⟩
  exact Prod.ext (show a.symm 0 = 0 from map_zero _) rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press
