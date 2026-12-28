/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Gets.Concat
import OAI.NumberTheory.HeckeWeil.T.Score.Refine

/-!
# Conditional shared labels by type refinement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter Topology
open scoped Classical

section

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y I : Type} [Finite X] [Finite Y] [Finite I]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

lemma sc_offer [Nonempty I] {u : Finset E} (hu : u.Nonempty)
    (hv : V.Separates) (hw : W.Separates) (_hs : V.Score s) (ht : W.Score t)
    (f : X → Y) (l : X → Option I)
    (flag : ∀ a ∈ u, ∀ x y, W.rel a (f x) (f y) → (l x).isSome = (l y).isSome)
    (cover : ∀ y, ∃ x, f x = y)
    (fill : ∀ x (k : Option I), (l x).isSome = k.isSome → ∃ x', f x' = f x ∧ l x' = k)
    (rel : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y) ∧ (a ∈ u → l x = l y))
    (cost : ∀ x, s x = t (f x) -
      (l x).elim 0 (fun _ => (width u + C.c) * Real.log (Nat.card I)))
    (get : ∀ x, T x = U (f x)) :
    P.score V s T ≤ P.score W t U := by
  let := Fintype.ofFinite I
  obtain ⟨a, ha⟩ := hu
  let d := (width u + C.c) * Real.log (Nat.card I)
  choose rep rep_eq using cover
  let bit (y : Y) := (l (rep y)).isSome
  have hb (x) : bit (f x) = (l x).isSome :=
    flag a ha _ _ (by rw [rep_eq])
  have read (b) (h : b ∈ u) : W.Has b bit :=
    fun _ _ e => flag b h _ _ (by rw [rep_eq, rep_eq]; exact e)
  let F (b : Bool) (k : Option I) : K := if b = k.isSome then 1 else 0
  let q (b : Bool) (_ : Option I) := if b then -d else 0
  have paid (b) : P.score (ghzView u (Option I)) (q b) (F b) = ↑(0 : ℝ) := by
    cases b
    · have h : F false = Pi.single none 1 := by ext i; cases i <;> simp [F]
      rw [h, P.sc_single]
      simp [q]
    have h : P.score (ghzView u I) (fun _ => -d) (fun _ => 1) = ↑(0 : ℝ) := by
      rw [P.ghz_score ⟨_, ha⟩]
      simp only [Tariff.scalar_one, zero_add, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const,
        ← WithBot.coe_add, d, Nat.card_eq_fintype_card, neg_add_cancel]
    refine Eq.trans ?_ h
    symm
    refine P.sc_embed some (Option.some_injective _) ?_ (fun _ _ => rfl) (fun _ => rfl) ?_
    · simp [ghzView]
    · rintro (_ | i) hi
      · simp [F] at hi
      exact ⟨_, rfl⟩
  have h := P.sc_refine hw ht ⟨_, ha⟩ read U F q (fun _ => 0) paid
  simp only [add_zero] at h
  refine le_of_eq (Eq.trans ?_ h)
  have sep : (ghzView u (Option I)).Separates := fun _ _ r => r a ha
  refine P.sc_match_sep hv (hw.prod sep) id (fun x => (f x, l x)) rel
    (fun x _ => ⟨_, rfl⟩) ?_ ?_ ?_
  · rintro ⟨y, k⟩ hy
    obtain ⟨x, rfl⟩ : ∃ x, f x = y := ⟨_, rep_eq y⟩
    have e : (l x).isSome = k.isSome := by
      by_contra hn
      simp [F, hb, hn] at hy
    obtain ⟨z, hz, hk⟩ := fill x k e
    exact ⟨z, Prod.ext hz hk⟩
  · intro x
    rw [hb, id_eq, cost]
    cases l x <;> simp [q, d, sub_eq_add_neg]
  · intro x
    simp [F, hb, get]

end Price
end

variable {K R : Type} [Field K] [Finite R]

namespace Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g : Gen K R}

open Ctx

/-- Sites of a zone of temperatures. -/
def Ctx.zone (r : ℝ) (s : Finset Plane) := (insert 0 s).image (cloud r)

lemma Ctx.zone_ne (r : ℝ) (s : Finset Plane) : (zone r s).Nonempty :=
  (Finset.insert_nonempty _ _).image _

namespace Gets

lemma supply (hg : g.In s) (I : Type) [Finite I] :
    Gets C r s ((width (zone r s) + C.c) * Real.log (Nat.card I))
      (concat s (fun _ : I => g)) g := by
  let H := fun _ : I => g
  have k := in_concat (g := H) (fun _ => hg) (t := s) le_rfl
  rcases isEmpty_or_nonempty I with hem | hne
  · refine Gets.zero k hg ?_ _
    ext j x; exact isEmptyElim x.1
  refine ⟨k, hg, ?_⟩
  intro P X _ V u hv hu A B t ht a
  let f := Option.map (show (concat s H).X → g.X from fun i => i.2)
  let l := Option.map (fun i : (concat s H).X => i.1)
  have here (b x y) :
      (opt t (concat s H).view).rel b x y ↔
        (opt t g.view).rel b (f x) (f y) ∧ (b ∈ insert 0 s → l x = l y) := by
    cases x <;> cases y
    · simp
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · exact ⟨fun n => ⟨n, fun hb =>
        False.elim (n (Finset.insert_subset_insert _ ht hb))⟩, fun h => h.1⟩
    · rename_i x y
      obtain ⟨i, x⟩ := x
      obtain ⟨j, y⟩ := y
      simp only [f, l]
      erw [some_rel (k.mono ht), some_rel (hg.mono ht)]
      simp only [Finset.mem_insert]
      change _ ↔ _ ∧ (b ∈ live s → some i = some j)
      simp only [Option.some.injEq]
      by_cases hb : b ∈ live s
      · constructor
        · intro e
          have z : i = j := hasConcat (g := H) (fun _ => hg) hb e
          subst j; exact ⟨(rel_sumView ..).mp e, fun _ => rfl⟩
        · rintro ⟨e, z⟩; cases z hb; exact (rel_sumView ..).mpr e
      · exact iff_of_true (by_contra fun n => hb (k ⟨_, _, n⟩))
          ⟨by_contra (fun n => hb (hg ⟨_, _, n⟩)), fun z => (hb z).elim⟩
  rw [test_eq, test_eq]
  refine P.sc_offer (zone_ne r s) (Ctx.sep hv (k.mono ht) _) (Ctx.sep hv (hg.mono ht) _)
    (hwgt hu (k.mono ht) ..) (hwgt hu (hg.mono ht) ..)
    (fun i => (i.1, f i.2)) (fun i => l i.2) ?_ ?_ ?_ ?_ ?_ ?_
  · intro b hb i j h
    obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp hb
    have z := h.2 b rfl (Finset.insert_subset_insert _ ht hbs)
    rcases i with ⟨_, _ | _⟩ <;> rcases j with ⟨_, _ | _⟩ <;> first | rfl | contradiction
  · rintro ⟨z, _ | x⟩
    · exact ⟨(z, none), rfl⟩
    · exact ⟨(z, some ⟨hne.some, x⟩), rfl⟩
  · rintro ⟨z, _ | ⟨_, x⟩⟩ (_ | j) e <;> try contradiction
    · exact ⟨(z, none), rfl, rfl⟩
    · exact ⟨(z, some ⟨j, x⟩), rfl, rfl⟩
  · simp [H, vw, here, zone, forall_and, and_assoc, -Finset.image_insert, -Finset.mem_insert]
    grind
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> simp [wgt, H, f, l, concat]
    ring
  · rintro ⟨z, _ | ⟨i, x⟩⟩ <;> rfl

end Gets
end Gen

end OAI.NumberTheory.HeckeWeil.T
