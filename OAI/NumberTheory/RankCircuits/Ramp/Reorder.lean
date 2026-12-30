/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank: sparse legality; rename joint lemma heat_joint.

public import OAI.NumberTheory.RankCircuits.Ramp.Relates

/-!
Associativity up to output relabeling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf

section Standard
variable {P : Type} {K L M : Channel P} {r s : ℝ}

theorem TVPair.symm (h : TVPair K L r) : TVPair L K r := by
  obtain ⟨e,h⟩ := h
  refine ⟨e.symm, fun p => ?_⟩
  rw [← Prob.tv_equiv _ _ e, Prob.map_map, Prob.tv_comm]
  simpa using h p

theorem TVPair.trans (hk : TVPair K L r) (hl : TVPair L M s) :
    TVPair K M (r+s) := by
  obtain ⟨e,hk⟩ := hk
  obtain ⟨f,hl⟩ := hl
  refine ⟨e.trans f, fun p => ?_⟩
  exact (Prob.tv_triangle _ _ _).trans
    (add_le_add ((Prob.tv_map _ _ f).trans (hk p)) (hl p))

theorem TVPair.assoc (K L M : Channel P) :
    TVPair ((K.prod L).prod M) (K.prod (L.prod M)) 0 :=
  ⟨Equiv.prodAssoc _ _ _, fun _ => le_of_eq (Prob.tv_self _)⟩

theorem TVPair.swap (K L : Channel P) :
    TVPair (K.prod L) (L.prod K) 0 := by
  refine ⟨Equiv.prodComm _ _, fun p => ?_⟩
  change (((K.k p).prod (L.k p)).map Prod.swap).tv ((L.k p).prod (K.k p)) ≤ _
  rw [Prob.map_swap, Prob.tv_self]

end Standard

variable {G : Scale} {P Q A B T : Obj.{0}}

theorem Relates.symm {K L : HChannel P} (h : Relates G K L) : Relates G L K :=
  let ⟨r,tr,h⟩ := h; ⟨r,tr, by standardize with h; exact h.symm⟩

theorem Relates.trans {K L M : HChannel P} (h : Relates G K L) (k : Relates G L M) :
    Relates G K M :=
  let ⟨r,tr,h⟩ := h; let ⟨s,ts,k⟩ := k
  ⟨r+s,by trop, by standardize with h k; exact h.trans k⟩

open HChannel

theorem assoc (K L M : HChannel P) :
    Relates G (prod (prod K L) M) (prod K (prod L M)) :=
  ⟨0,by trop, by standardize; exact TVPair.assoc ..⟩

theorem swap (K L : HChannel P) : Relates G (prod K L) (prod L K) :=
  ⟨0,by trop, by standardize; exact TVPair.swap ..⟩

theorem toggle (K L M : HChannel P) :
    Relates G (prod (prod K L) M) (prod (prod K M) L) :=
  (assoc ..).trans (((Relates.refl K).prod (swap L M)).trans (assoc ..).symm)

theorem pull_prod (K L : HChannel P) (f : Q ⟶ᵢ P) :
    pull (prod K L) f = prod (pull K f) (pull L f) := by standardize; rfl

theorem boil_prod [Testable P] [Testable A] [Testable B]
    [fa : HFinite A] [na : Nonempty A] [fb : HFinite B] [nb : Nonempty B]
    (c : P → A → ℝˢ) (d : P → B → ℝˢ) (lc : Legal c) (ld : Legal d) :
    prod (boil c) (boil d) =
      boil (fun p (z : A ×ᵢ B) => c p (ifst z) + d p (isnd z)) := by
  obtain ⟨f,rfl⟩ := getArray lc
  obtain ⟨g,rfl⟩ := getArray ld
  standardize with fa na fb nb
  unfold heat Channel.prod
  simp [prod_gibbs]

theorem heat_joint [Testable P] [Testable A] [Testable B] [fa : HFinite A] [fb : HFinite B] [na : Nonempty A] [nb : Nonempty B]
    [Nonempty (A ×ᵢ B)] [HFinite T]
    (C : P → A → ℝˢ) (D : P → B → ℝˢ) (t : P → T)
    (lc : Legal C) (ld : Legal D) :
    Relates G (prod (tagged C t) (boil D))
      (tagged (fun p (z : A ×ᵢ B) => C p (ifst z) + D p (isnd z)) t) := by
  unfold tagged
  rw [← boil_prod C D lc ld]
  exact toggle (boil C) (delta (opack t)) (boil D)

end OAI.NumberTheory.RankCircuits.Ramp
