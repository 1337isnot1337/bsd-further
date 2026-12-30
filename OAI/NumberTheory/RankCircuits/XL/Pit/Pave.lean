/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open Function

variable {p : Nat.Primes}

open Wash Classical
namespace Floor

variable {α ρ : Type} [Fintype ρ]
variable (F : Floor α ρ) (w : Weight α)

section normalize

def marks (l : Word α) : ℤ := ∑ i, cnt l (F.key i)

variable {w} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {f : α → A}

def Stuck (p : Nat.Primes) (w : Weight α) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (f : α → A)
    : Prop :=
  ∀ i, Dye p w f (F.tile i).left (F.tile i).right

lemma shorten (i : ρ) (l k) (e : l.Perm ((F.tile i).left ++ k)) :
    (F.marks ((F.tile i).right ++ k)).toNat < (F.marks l).toNat := by
  simp only [marks,cnt_perm.mpr e,cnt_append,Pi.add_apply,left_key,right_key,
    zero_add,Finset.sum_add_distrib]
  rw [Fintype.sum_ite_eq']
  have : 0 ≤ ∑ j, cnt k (F.key j) := Finset.sum_nonneg (fun _ _ => cnt_ge _ _)
  omega

/-- Among words tied to l with the same balance, minimize the total number of marks.
The resulting word has the least count at each mark among all words of that balance. -/
lemma least_marks (h : F.Stuck p w f) (l : Word α) :
    ∃ s, F.balance l = F.balance s ∧ Dye p w f l s ∧
      ∀ t, F.balance s = F.balance t → ∀ i, cnt s (F.key i) ≤ cnt t (F.key i) := by
  let S := {s | F.balance l = F.balance s ∧ Dye p w f l s}
  let order := measure fun s => (F.marks s).toNat
  obtain ⟨s, ⟨bs, ds⟩, least⟩ := order.wf.has_min S ⟨l, rfl, Dye.refl _⟩
  refine ⟨s, bs, ds, ?_⟩
  intro t e i
  by_contra! hi
  -- An excess at i supplies the whole left side of tile i.
  obtain ⟨k, hk⟩ := F.extra e hi
  refine least ((F.tile i).right ++ k) ?_ (F.shorten i s k hk)
  refine ⟨?_, ds.trans ((Dye.perm hk).trans ((h i).append_right k))⟩
  rw [bs, F.balance_perm hk, balance_append, balance_tile, balance_append]

lemma dye (h : F.Stuck p w f) {l m} (e : F.balance l = F.balance m) : Dye p w f l m := by
  obtain ⟨s, bs, ds, hs⟩ := F.least_marks h l
  obtain ⟨t, bt, dt, ht⟩ := F.least_marks h m
  rw [bs, bt] at e
  have perm := F.same e fun i => le_antisymm (hs t e i) (ht s e.symm i)
  exact ds.trans ((Dye.perm perm).trans dt.symm)

/-- For equal masses it suffices to match the balance away from the prime.
Pad the smaller prime coordinate with copies of the prime. A tie preserves
mass, so the padding must be empty. -/
lemma dye_of_mass (h : F.Stuck p w f) {l m} (hm : w.mass l = w.mass m)
    (e : ∀ a, F.balance l (some a) = F.balance m (some a)) : Dye p w f l m := by
  wlog le : F.balance l none ≤ F.balance m none generalizing l m
  · exact (this hm.symm (fun a => (e a).symm) (le_of_not_ge le)).symm
  obtain ⟨n, hn⟩ := Int.le.dest le
  have tie : Dye p w f (l ++ List.replicate n none) m := by
    apply F.dye h
    rw [balance_append]
    funext x
    rw [Pi.add_apply]
    cases x with
    | none =>
      rw [← hn, add_right_inj]
      simp [balance, cnt, key, List.count_replicate]
    | some a =>
      rw [← e a, add_eq_left]
      simp [balance, cnt, key, List.count_replicate]
  have mass := tie.1
  rw [Weight.mass_append, hm, add_eq_left] at mass
  have empty := w.length_le_mass (List.replicate n none)
  rw [mass, List.length_replicate] at empty
  simpa [Nat.eq_zero_of_le_zero empty] using tie

end normalize

lemma balance_single_none (a : α) : F.balance [none] (some a) = 0 := by
  simp [balance,cnt,key]

end Floor

theorem Floor.page
    {α ρ : Type} [Finite α] [Finite ρ]
    (F : Floor α ρ) (w : Weight α)
    (d : ℕ) (bound : Nat.card α ≤ d + Nat.card ρ)
    : ∃ color : α → Fin d → ℤ,
      ∀ {p : Nat.Primes} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {f : α → A},
        F.Stuck p w f → Ties p ⟨w, color⟩ f := by
  cases nonempty_fintype α
  cases nonempty_fintype ρ
  let g (i : ρ) := (F.tile i).mark
  have inj : Injective g := by
    intro i j e
    have he : F.key i = F.key j := congrArg some e
    exact F.unique (F.belongs i) (he.symm ▸ F.belongs j)
  let U := {a // a ∉ Set.range g}
  obtain ⟨e⟩ : Nonempty (U ↪ Fin d) :=
    Embedding.nonempty_of_card_le (by
      unfold U
      rw [Fintype.card_fin, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card,
        (show Nat.card {a // a ∈ Set.range g} = _ from Nat.card_range_of_injective inj)]
      omega)
  let c (a : α) := extend e (fun u => F.balance [some a] (some u.val)) 0
  let t : Tone α (Fin d) := ⟨w, c⟩
  have tail (u : U) (l) : t.tail l (e u) = F.balance l (some u.val) := by
    induction l with
    | nil => simp [balance, cnt_nil]
    | cons x l ih =>
      rw [Tone.tail_cons, Pi.add_apply, ih, show x :: l = [x] ++ l from rfl, balance_append,
        Pi.add_apply, add_left_inj]
      cases x with
      | none => rw [balance_single_none]; rfl
      | some a => change c a _ = _; exact e.injective.extend_apply _ _ u
  refine ⟨c, ?_⟩
  intro p A _ _ f h l m hm ht
  apply F.dye_of_mass h hm
  intro a
  by_cases ha : a ∈ Set.range g
  · obtain ⟨i, rfl⟩ := ha
    exact (F.balance_key l i).trans (F.balance_key m i).symm
  · let u : U := ⟨a, ha⟩
    exact (tail u l).symm.trans ((congrFun ht (e u)).trans (tail u m))

end OAI.NumberTheory.RankCircuits.XL.Pit
