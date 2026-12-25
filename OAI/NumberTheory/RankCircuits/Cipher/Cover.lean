/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Leaf.RV

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace Cipher
open Leaf

variable {P A B I : Type}

def Cover (x : P → A) := ∃ Q : Type, Finite Q ∧ Nonempty Q ∧ ∃ e : P ≃ A × Q, ∀ p, x p = (e p).1

namespace Cover

theorem equiv (e : P ≃ A) : Cover (e : P → A) :=
  ⟨Unit, inferInstance, inferInstance, e.trans (Equiv.prodPUnit _).symm, fun _ => rfl⟩

theorem fst [Finite B] [Nonempty B] : Cover (@Prod.fst A B) :=
  ⟨B, inferInstance, inferInstance, Equiv.refl _, fun _ => rfl⟩

theorem comp {x : P → A} {y : A → B} (h : Cover x) (k : Cover y) : Cover (fun p => y (x p)) := by
  obtain ⟨Q, _, _, e, s⟩ := h
  obtain ⟨R, _, _, d, t⟩ := k
  exact ⟨
    R × Q,
    inferInstance,
    inferInstance,
    (e.trans (d.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc ..),
    fun p => by dsimp only; rw [s, t]; rfl
  ⟩

theorem pi [Finite I] {x : P → A} (h : Cover x) : Cover (fun f : I → P => fun i => x (f i)) := by
  obtain ⟨Q, _, _, e, s⟩ := h
  exact ⟨
    I → Q,
    inferInstance,
    inferInstance,
    (Equiv.piCongrRight (fun _ => e)).trans (Equiv.arrowProdEquivProdArrow ..),
    fun f => funext fun i => s _
  ⟩

theorem uniform [Finite P] [Nonempty P] [Finite A] [Nonempty A] {x : P → A} (h : Cover x)
    : Uniform x := by
  obtain ⟨Q, _, _, e, s⟩ := h
  rw [funext s]
  exact (Uniform.equiv e).comp Uniform.fst

theorem exists_perm [Finite A] [Nonempty A] {x y : P → A} (h : Cover x) (k : Cover y)
    : ∃ w : Equiv.Perm P, ∀ p, x (w p) = y p := by
  obtain ⟨Q, _, _, e, s⟩ := h
  obtain ⟨R, _, _, d, t⟩ := k
  have z := Nat.card_congr (d.symm.trans e)
  rw [Nat.card_prod, Nat.card_prod] at z
  obtain ⟨g⟩ := Finite.card_eq.mp (Nat.eq_of_mul_eq_mul_left Nat.card_pos z)
  refine ⟨(d.trans ((Equiv.refl _).prodCongr g)).trans e.symm, fun p => ?_⟩
  rw [s, t, Equiv.trans_apply, e.apply_symm_apply]
  rfl

theorem exists_of_dvd [Finite P] [Nonempty P] [Finite A] (h : Nat.card A ∣ Nat.card P)
    : ∃ x : P → A, Cover x := by
  obtain ⟨n, h⟩ := h
  have : NeZero n := ⟨by rintro rfl; rw [Nat.mul_zero] at h; exact Nat.card_pos.ne' h⟩
  obtain ⟨e⟩ :=
    Finite.card_eq.mp (show Nat.card P = Nat.card (A × Fin n) by
      rw [h, Nat.card_prod, Nat.card_fin])
  exact ⟨_, (equiv e).comp fst⟩

theorem of_transitive
    [Finite P] [Nonempty P] {x : P → A} (h : ∀ a b, ∃ t : Equiv.Perm P, ∀ p, x p = a ↔ x (t p) = b)
    : Cover x := by
  let p := Classical.arbitrary P
  choose f hf using fun a => h a (x p)
  exact ⟨
    {q // x q = x p},
    inferInstance,
    ⟨⟨p, rfl⟩⟩,
    ((Equiv.sigmaFiberEquiv x).symm.trans
        (Equiv.sigmaCongrRight (fun a => (f a).subtypeEquiv (hf a)))).trans
      (Equiv.sigmaEquivProd A {q // x q = x p}),
    fun _ => rfl
  ⟩

/-- If every right translation of the target lifts to a right translation of the
source, the fibres are translates of one another. -/
theorem of_translations [Finite P] [AddGroup P] [AddGroup A] {x : P → A}
    (lift : ∀ d : A, ∃ t : P, ∀ p, x (p - t) = x p - d) : Cover x := by
  apply of_transitive
  intro a b
  obtain ⟨t, ht⟩ := lift (-b + a)
  refine ⟨Equiv.subRight t, fun p => ?_⟩
  rw [Equiv.subRight_apply, ht, sub_eq_iff_eq_add, add_neg_cancel_left]

theorem surj_add [Finite P] [AddGroup P] [AddGroup A] (f : P →+ A) (h : Function.Surjective f)
    : Cover (f : P → A) := by
  apply of_translations
  intro d
  obtain ⟨t, rfl⟩ := h d
  exact ⟨t, fun p => map_sub f p t⟩

end Cover
end Cipher
end OAI.NumberTheory.RankCircuits
