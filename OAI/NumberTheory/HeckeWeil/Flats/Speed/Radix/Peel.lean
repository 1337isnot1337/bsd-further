/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Expand

/-!
# Pack sparse subsets into a smaller buffer by private-neighbor peeling

The fan's high expansion rate lets us remove many active points
at once: all with a private neighbor (counting edge multiplicity).
Collect all edges that are private while their source is active.
After logarithmically many rounds choose the least such edge
at each source. These edges form a matching for packing payloads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {E I J : Type}

lemma pop_fibre [Finite E] [Fintype J] (t : E → J) (x : E → Prop) :
    ∑ j, pop (fun e => t e = j ∧ x e) = pop x := by
  let := Fintype.ofFinite E
  simp only [pop_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : x e <;> simp [h]

/-- One per hit, plus one per multiple hit. -/
private lemma hits_excess [Finite E] [Finite J] (t : E → J) (x : E → Prop)
    {z : J → Prop} (hz : ∀ j, z j → ¬ solo t x j) :
    pop (hits t x) + pop z ≤ pop x := by
  let := Fintype.ofFinite J
  rw [pop_eq, pop_eq, ← Finset.sum_add_distrib, ← pop_fibre t x]
  refine Finset.sum_le_sum fun j _ => ?_
  let fibre := {e // t e = j ∧ x e}
  by_cases h : z j
  · have two : 1 < Nat.card fibre := by
      rw [← not_le, Finite.card_le_one_iff_subsingleton]
      intro small
      apply hz j h
      intro e e' a b a' b'
      exact congrArg Subtype.val (Subsingleton.elim (α := fibre) ⟨e, a, b⟩ ⟨e', a', b'⟩)
    apply le_trans (b := 2) _ two
    split_ifs <;> decide
  · rw [ite_eq_right h, add_zero]
    split
    next hit =>
      obtain ⟨e, a, b⟩ := hit
      have : Nonempty fibre := ⟨⟨e, a, b⟩⟩
      exact Nat.card_pos (α := fibre)
    · exact Nat.zero_le _

namespace Peel

variable (f : I × Fin 16 → J)

/-- On active sources: private edges. -/
def privateMask (a : I → Prop) : I → Fin 16 → Prop :=
  let s := solo f (fun e => a e.1)
  fun i k => s (f (i, k))

/-- Active left over after peeling. -/
def nextMask (a : I → Prop) : I → Prop :=
  let p := privateMask f a
  fun i => a i ∧ ¬ ∃ k, p i k

/-- Remaining sources hit only multiple hits, hence few by expansion. -/
lemma drop [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    2 * pop (nextMask f a) ≤ pop a := by
  let b := nextMask f a
  have hb : pop b ≤ sparse I :=
    (pop_mono (a := b) (fun _ h => h.1)).trans ha
  have : 13 * pop a + 13 * pop b ≤ pop a * 16 := by
    apply (Nat.add_le_add (hf a ha) (hf b hb)).trans
    have e := pop_lift (J := Fin 16) a
    rw [Nat.card_fin] at e
    rw [← e]
    apply hits_excess
    rintro j ⟨⟨i, k⟩, rfl, _, h⟩ sing
    exact h ⟨k, sing⟩
  change 2 * pop b ≤ _
  omega

@[oom_hint] def rounds (I : Type) := Nat.clog 2 (Nat.card I) + 1

/-- Masks through time. -/
def states (a : I → Prop) :=
  run (rounds I) a fun _ u => nextMask f u

/-- An edge qualifies if it is private in some round with its source active. -/
def candidates (a : I → Prop) : I → Fin 16 → Prop :=
  let u := states f a
  let v := fun s : Fin (rounds I) => privateMask f (u s.castSucc)
  fun i k => ∃ s, u s.castSucc i ∧ v s i k

/-- Choose the least qualifying index once per source. -/
def pick (a : I → Prop) : I × Fin 16 → Prop :=
  let p := candidates f a
  fun e => p e.1 e.2 ∧ ∀ k, p e.1 k → e.2 ≤ k

lemma pick_gates [Finite I] [Finite J] :
    Gates (pick f) (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) := by
  wire [pick, candidates, states, nextMask, privateMask]
  oom

lemma step (a) (k : Fin (rounds I)) : states f a k.succ = nextMask f (states f a k.castSucc) := by
  rw [states, run_succ]

lemma anti (a) : Antitone (states f a) := by
  apply Fin.antitone_iff_succ_le.mpr; intro k
  rw [step]
  exact fun _ h => h.1

/-- Final mask is empty. -/
lemma finish [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    ∀ i, ¬ states f a (Fin.last _) i := by
  have g (k) : 2 ^ k.val * pop (states f a k) ≤ pop a := by
    induction k using Fin.induction with
    | zero => simp [states, run_zero]
    | succ k ih =>
      rw [step, Fin.val_succ, pow_succ, mul_assoc]
      apply le_trans _ ih
      exact Nat.mul_le_mul_left _ (drop f hf ((pop_mono (anti f a (Fin.zero_le _))).trans ha))
  rw [← pop_zero]
  by_contra h
  have h1 := g (Fin.last _)
  rw [Fin.val_last] at h1
  have h2 : 2 ^ rounds I ≤ Nat.card I := by
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans (h1.trans (pop_le _))
  exact (not_lt_of_ge h2) (by oom)

/-- Two candidates with the same target coincide. In the earlier
round both sources are active and the earlier edge is private. -/
lemma matching (a) : (edge Prod.fst f (pick f a)).Matching where
  right_unique := by
    rintro i j j' ⟨⟨i, k⟩, h, rfl, rfl⟩ ⟨⟨i', k'⟩, g, eq, rfl⟩
    change i' = i at eq
    subst i'
    have : k = k' := le_antisymm (h.2 _ g.1) (g.2 _ h.1)
    exact congrArg (fun l => f (i, l)) this
  left_unique := by
    rintro _ _ _ ⟨e, ⟨⟨s, h, priv⟩, _⟩, rfl, rfl⟩ ⟨e', ⟨⟨s', g, priv'⟩, _⟩, rfl, eq⟩
    apply congrArg Prod.fst
    rcases le_total s.castSucc s'.castSucc with le | le
    · exact priv e e' rfl h eq (anti f a le _ g)
    · exact priv' e e' eq.symm (anti f a le _ h) rfl g

lemma dom [Finite I] [Finite J] (hf : Fan f) {a} (ha : pop a ≤ sparse I) :
    (edge Prod.fst f (pick f a)).dom = a := by
  ext i
  constructor
  · rintro ⟨_, e, ⟨⟨s, h, _⟩, _⟩, rfl, _⟩
    exact anti f a (Fin.zero_le s.castSucc) _ h
  intro hi
  have someEdge : {k | candidates f a i k}.Nonempty := by
    by_contra none
    have stays (s) : states f a s i := by
      induction s using Fin.induction with
      | zero => exact hi
      | succ s ih =>
        rw [step]
        exact ⟨ih, fun ⟨k, h⟩ => none ⟨k, s, ih, h⟩⟩
    exact finish f hf ha i (stays _)
  obtain ⟨k, h, least⟩ := Set.exists_min_image _ id (Set.toFinite _) someEdge
  exact ⟨_, (i, k), ⟨h, least⟩, rfl, rfl⟩

end Peel

/-- The packing fabric. -/
lemma peel [Finite I] [Finite J] [Nonempty J] (size : Nat.card J = children I) :
    ∃ (f : Fabric I J) (pick : (I → Prop) → f.Knob),
      f.toll ≤ 2 ^ 100 * Nat.card I ∧
      Gates pick (2 ^ 100 * Nat.card I * (1 + Nat.clog 2 (Nat.card I))) ∧
      ∀ a, pop a ≤ sparse I → (f.get (pick a)).Matches a (f.get (pick a)).ran := by
  obtain ⟨t, h⟩ := fan_exists size
  exact ⟨.edges Prod.fst t, Peel.pick t, by oom, Peel.pick_gates t,
    fun a ha => ⟨Peel.matching t a, Peel.dom t h ha, rfl⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
