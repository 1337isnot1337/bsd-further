/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Splice

/-!
# Upper profiles controlling a central price

Splicing and splitting as in OAI.NumberTheory.Transcendence/Tensor/WireGeometry/Crossing
and OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open Knot
open scoped Classical

variable {J S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

lemma leg_vol_le {A X : Type} [Finite A] [Nonempty A] [Finite X]
    (M : Layout S A) (s : S) (g : A → X)
    (h : ∀ a b, g a = g b → M.rel s a b) :
    vol (M.Leg s) ≤ vol X := by
  apply log_le_log (by exact_mod_cast Nat.card_pos)
  norm_cast
  refine Nat.card_le_card_of_injective (fun x => g x.out) ?_
  intro x y e
  simpa only [M.coord_out] using (M.coord_eq_iff ..).mpr (h _ _ e)

def place (site : J → Knot → S) (z : Grid J) : J → S := fun j => site j (z j)

/-- A moving leg carries just its index. A fixed leg remembers its knot as well.
Every auxiliary wire added in the induction has two fixed legs. -/
def sched (site : J → Knot → S) (z : Grid J) : J ⊕ J × Knot → S :=
  Sum.elim (place site z) (Function.uncurry site)

def Controls (p : QPrice S v na k) (site : J → Knot → S) (cap : J → ℝ) (F : Grid J → ℝ) (B : ℝ)
    : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (M' : Layout (J ⊕ J × Knot) A),
    (∀ j, vol (M'.Leg (.inl j)) ≤ cap j)
      → ∀ (T : A → K) (r : ℝ),
        (∀ z, p.val (M'.map (sched site z)) T ≤ ↑(r + F z))
          → p.val (M'.map (sched site (fun _ => M))) T ≤ ↑(r + B)

variable {p : QPrice S v na k} {site : J → Knot → S}
variable {cap : J → ℝ} {F : Grid J → ℝ} {B : ℝ}

private lemma sched_update {I : Type} (N : Layout (J ⊕ J × Knot) I)
    (j : J) (hj : Sum.inl j ∉ N.supp) (z : Grid J) (q : Knot) :
    N.map (sched site (Function.update z j q)) = N.map (sched site z) := by
  apply N.map_congr
  rintro (l|s) hs
  · change site l _ = site l (z l)
    have ne : l ≠ j := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]
  · rfl

variable [Fintype J]

def segmentSites (site : J → Knot → S) := Finset.univ.image (Function.uncurry site)

def toll (p : QPrice S v na k) (site : J → Knot → S) := p.width (segmentSites site) * log 2

lemma Controls.split {t s e cost : ℝ} (hc : e + toll p site ≤ cost) {j : J}
    (hL : Controls p site cap (shave t F j s L) B)
    (hR : Controls p site cap (shave t F j s R) B)
    (h : ∀ {X : Type} [Fintype X] [Nonempty X], vol X ≤ cap j →
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (V V' : Quad X Y → K),
        V + V' = tmul (wire X K) (wire Y K) ∧
        Routes p V (site j) t s e L ∧ Routes p V' (site j) t s e R) :
    Controls p site cap F (B + cost) := by
  intro A _ _ M' hM T r hT
  obtain ⟨X, I, _, _, _, N, f, hcard, hj, rfl⟩ := M'.exists_split (.inl j)
  have : Nonempty I := ⟨(f Classical.ofNonempty).2⟩
  let := Fintype.ofFinite X
  let U := T ∘ f.symm
  let W := (Layout.atom (.inl j) X).prod N
  simp_rw [Layout.map_comap, show T = U ∘ f by ext; simp [U], p.val_comap] at hT ⊢
  obtain ⟨Y, _, _, V, V', he, hv, hv'⟩ := h (X := X) (by simpa only [vol, hcard] using hM j)

  -- The new wire changes no moving coordinate, so the original cap still applies.
  let Z := W.prod (Layout.wire (.inr (j, R)) (.inr (j, L)) Y)
  have capZ (l : J) : vol (Z.Leg (.inl l)) ≤ cap l := by
    refine le_trans (leg_vol_le _ _ ((W.comap f).coord (.inl l) ∘ f.symm ∘ Prod.fst) ?_) (hM l)
    intro x y heq
    have e₀ := ((W.comap f).coord_eq_iff _ _ _).mp heq
    change W.rel _ (f (f.symm x.1)) (f (f.symm y.1)) at e₀
    exact ⟨by simpa only [Equiv.apply_symm_apply] using e₀, by simp [Layout.wire]⟩
  have child (z) : Z.map (sched site z) =
      (W.map (sched site z)).prod (Layout.wire (site j R) (site j L) Y) := by
    simp only [Z, Layout.wire, Layout.map_prod, Layout.map_atom]
    rfl
  have split (z) : W.map (sched site z) =
      (Layout.atom (site j (z j)) X).prod (N.map (sched site z)) := by
    rw [show W = (Layout.atom (.inl j) X).prod N from rfl, Layout.map_prod, Layout.map_atom]
    rfl
  change ∀ z, p.val (W.map (sched site z)) U ≤ _ at hT
  simp_rw [split] at hT

  -- Each branch can either stay or pull. Use the cheaper route at each grid point.
  have branch {q : Knot} (hq : Controls p site cap (shave t F j s q) B)
      {D : Quad X Y → K} (hd : Routes p D (site j) t s e q) :
      p.val (Z.map (sched site (fun _ => M))) (join U D) ≤
        ↑(r + e + p.dist (site j R) (site j L) * vol Y + B) := by
    apply hq Z capZ
    intro z
    rw [child, split, shave]
    rcases min_choice (F z) (F (Function.update z j q) + (coord t (z j) - coord t q) * s) with hl|hr
    · rw [hl]
      refine (val_join p _ U D _ _ _ _).trans ((add_le_add (hT z) (hd _ _ (.inl rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)
    · rw [hr]
      have hl := hT (Function.update z j q)
      rw [sched_update N j hj, Function.update_self] at hl
      refine (val_join p _ U D _ _ _ _).trans ((add_le_add hl (hd _ _ (.inr rfl))).trans ?_)
      rw [← WithBot.coe_add, WithBot.coe_le_coe]
      exact le_of_eq (by ring)

  -- The two branches sum to the original tensor times the auxiliary wire.
  have both := max_le (branch hL hv) (branch hR hv')
  have hs : (Z.map (sched site fun _ => M)).supp ⊆ segmentSites site := by
    rw [Layout.supp_map]
    rintro _ ⟨i | i, _, rfl⟩
    · exact Finset.mem_image.mpr ⟨(i, M), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hn : (segmentSites site).Nonempty :=
    ⟨site j M, Finset.mem_image.mpr ⟨(j, M), Finset.mem_univ _, rfl⟩⟩
  have u := le_trans (p.val_add_le hn hs _ _) (add_le_add both le_rfl)
  rw [join_add U he, child, p.val_tmul, p.val_wire, ← WithBot.coe_add] at u
  refine WithBot.le_of_add_le_add_right
    (by simp only [ne_eq, WithBot.coe_ne_bot, not_false_eq_true]) (u.trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  unfold toll at hc
  unfold vol
  linarith only [hc]

end OAI.NumberTheory.RankCircuits.Geo
