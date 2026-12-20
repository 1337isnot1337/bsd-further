/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Clock
public import OAI.NumberTheory.HeckeWeil.G.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Bound calculus -/

open OAI.NumberTheory.HeckeWeil.AR

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {s : Finset P}
variable {A B : S.F} {x : S.X A} {y : S.X B} {a b : ℝ}

namespace FeeBound

lemma mono (h : FeeBound T s x a) (hab : a ≤ b) : FeeBound T s x b :=
  fun _ _ hm => (h hm).trans hab

lemma restrict {t} (h : FeeBound T s x a) (ht : T.must ⊆ t) (hst : t ⊆ s) :
    FeeBound T t x a :=
  fun _ _ hm => (T.fee_mono hm x ht hst).trans (h hm)

lemma act (h : FeeBound T s x a) (g : A ⟶ᵍ B) : FeeBound T s (g ▷ᵍ x) a := by
  intro m z hm
  rw [← S.fee_act s g⁻¹ᵍ, Web.inv_act]
  exact h (T.act _ hm)

lemma mix (I : Slots) {x : S.X (S.F.copy I ▣ A)}
    (h : FeeBound T s x a) (g : I.GLQ) : FeeBound T s (mix I g x) a := by
  intro m z hm
  rw [← S.fee_mix s I g.symm, mix_symm]
  exact h (T.mix I _ hm)

lemma shift (h : FeeBound T s x a) (r : ℝ) : FeeBound T s (shift x r) a :=
  fun _ _ hm => (S.fee_shift s x r (T.length hm)).le.trans (h hm)

lemma swap (h : FeeBound T s (x ⊗ᵍ y) a) : FeeBound T s (y ⊗ᵍ x) a := by
  simpa using h.act (S.F.swap A B)

end FeeBound

namespace ChargeBound

lemma fee (h : ChargeBound T s x a) : FeeBound T s x a := by
  intro m z hm
  have e := h .two (T.ten (T.zero _) hm)
  rwa [S.fee_ten s _ _ (T.length (T.zero _)) (T.length hm), S.fee_zero, zero_add] at e

lemma mono (h : ChargeBound T s x a) (hab : a ≤ b) : ChargeBound T s x b :=
  fun I => (h I).mono hab

lemma act (h : ChargeBound T s x a) (g : A ⟶ᵍ B) : ChargeBound T s (g ▷ᵍ x) a :=
  fun I => by simpa using (h I).act (S.F.id _ ⊠ᵍ g)

lemma mix (I : Slots) {x : S.X (S.F.copy I ▣ A)}
    (h : ChargeBound T s x a) (g : I.GLQ) : ChargeBound T s (mix I g x) a := by
  intro J
  have p := ((h J).swap.act (S.F.assoc ..)).mix I g
  rw [Blocks.mix_ten] at p
  have p' := p.act (S.F.assoc ..)⁻¹ᵍ
  rw [Web.inv_act] at p'
  exact p'.swap

lemma shift (h : ChargeBound T s x a) (r : ℝ) : ChargeBound T s (shift x r) a :=
  fun I => by rw [ten_shift]; exact (h I).shift r

lemma swap (h : ChargeBound T s (x ⊗ᵍ y) a) : ChargeBound T s (y ⊗ᵍ x) a := by
  simpa using h.act (S.F.swap A B)

lemma addClock (h : ChargeBound T s x a) (I : Slots) :
    ChargeBound T s (S.X.o (S.F.copy I) ⊗ᵍ x) a := by
  intro J
  have p := (h (J.prod I)).act ((S.F.fuse J I)⁻¹ᵍ ⊠ᵍ S.F.id A)
  rw [Web.act_par, Web.act_zero, Web.act_id, ← S.X.ten_zero] at p
  simpa only [Web.act_assoc] using p.act (S.F.assoc ..)

end ChargeBound

end OAI.NumberTheory.HeckeWeil.G
