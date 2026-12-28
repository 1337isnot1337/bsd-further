/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Bisect
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Setoid.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv

/-! Respecting an arbitrary partition. -/

variable {A X Y : Type} (k : X → Y)

/-- Work within buckets. -/
lemma factors_keeps [Finite A] [Finite X] {n : ℕ}
    (bound : Nat.card X ≤ 2^n) (p : A → Perm X) (ok : ∀ a, Keeps k (p a)) :
    Factors (2 * n - 1) p (Keeps k) :=
  factors_bucket k (fun _ q => factors ((Finite.card_subtype_le _).trans bound) q) p ok

namespace Partition

def size (y : Y) := Nat.card (Bucket k y)

variable [Finite X]

def code (y) : Bucket k y ≃ Fin (size k y) :=
  Finite.equivFin (Bucket k y)

/-- Number each bucket. Permute equal-sized buckets without changing the numbers. -/
private lemma action_exists :
    ∃ m : Grouped (size k) →* Perm X,
      ∀ q x, k (m q x) = join (size k) q (k x) := by
  let T := Σ y, Fin (size k y)
  let e : X ≃ T := (sigmaFiberEquiv k).symm.trans (sigmaCongrRight (code k))
  let act : Grouped (size k) →* Perm T :=
    { toFun q := sigmaCongr (join (size k) q) fun y => finCongr (keeps_join _ q y).symm
      map_one' := Equiv.ext fun x => rfl
      map_mul' p q := Equiv.ext fun x => by
        have h := congrArg (fun g : Perm Y => g x.1) (map_mul (join (size k)) p q)
        exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (size k) h)).mpr rfl) }
  refine ⟨e.symm.permCongrHom.toMonoidHom.comp act, fun q x => ?_⟩
  exact congrArg Sigma.fst (e.apply_symm_apply (act q (e x)))

omit [Finite X] in
/-- A permutation respecting the partition permutes classes of each size. -/
lemma descend (p : Perm X) (ok : Respects k p) :
    let c := Quotient.mk (Setoid.ker k)
    ∃ q, ∀ x, c (p x) = join (size c) q (c x) := by
  intro c
  let g : Perm (Quotient (Setoid.ker k)) := Quotient.congr p fun x y => (ok x y).symm
  have act (x) : c (p x) = g (c x) := rfl
  have same : Keeps (size c) g := by
    intro y
    symm
    apply Nat.card_congr
    exact p.subtypeEquiv (fun x => by rw [act, g.injective.eq_iff])
  obtain ⟨q, hq⟩ := exists_grouped (size c) g same
  rw [← hq] at act
  exact ⟨q, act⟩

end Partition

open Partition in
/-- Factor keeping partition, by within-bucket and between-bucket permutations. -/
lemma factors_respects [Finite A] [Finite X] {n : ℕ}
    (bound : Nat.card X ≤ 2^n) (p : A → Perm X) (ok : ∀ a, Respects k (p a)) :
    Factors (2 * (2 * n - 1)) p (Respects k) := by
  let c := Quotient.mk (Setoid.ker k)
  have eq x y : c x = c y ↔ k x = k y := Quotient.eq
  -- Factor the induced permutations in parallel, one family for each class size.
  obtain ⟨lift, hlift⟩ := action_exists c
  choose q h using fun a => descend k (p a) (ok a)
  have count := (Nat.card_le_card_of_surjective c Quotient.mk_surjective).trans bound
  have layers : Factors (2 * n - 1) q :=
    Factors.pi fun _ => factors ((Finite.card_subtype_le _).trans count) _
  have outer : Factors (2 * n - 1) (fun a => lift (q a)) (Respects k) := by
    apply layers.map lift
    intro r _ x y
    rw [← eq, ← eq, hlift, hlift, (join (size c) r).injective.eq_iff]

  -- Removing the class permutation leaves a permutation inside each class.
  let inside a := (lift (q a))⁻¹ * p a
  have fixed a : Keeps k (inside a) := by
    intro x
    apply (eq _ _).mp
    apply (join (size c) (q a)).injective
    rw [← hlift, ← h]
    simp [inside, c]
  have inner : Factors (2 * n - 1) inside (Respects k) :=
    (factors_keeps k bound inside fixed).mono fun _ => Keeps.respects k
  simpa [inside, two_mul (2 * n - 1)] using outer.mul inner
