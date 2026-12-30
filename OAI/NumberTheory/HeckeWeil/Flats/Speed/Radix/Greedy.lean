/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Expand

/-!
# A partial matching with sparse residuals

Given two masks of equal population, build a matching by scanning
edges of a rich graph. We always pick up a match when both ends
are in the masks and not taken yet. Not trying for low depth;
linear gate cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I : Type}

@[oom_inline] abbrev PairMask (I : Type) := (I → Prop) × (I → Prop)

/-- A matching on the indicated sides except for equally sparse residuals. -/
structure Almost (r : Link I I) (p : PairMask I) : Prop where
  matching : r.Matching
  dom : r.dom ≤ p.1
  ran : r.ran ≤ p.2
  eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j)
  few : pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ sparse I

namespace Greedy
variable {n : ℕ} (s t : Fin n → I)

/-- Active flags: clear both upon match. -/
def flags (p : PairMask I) :=
  run n p fun e q =>
    (writeAt (s e) q.1 (q.1 (s e) ∧ ¬ q.2 (t e)),
     writeAt (t e) q.2 (q.2 (t e) ∧ ¬ q.1 (s e)))

/-- Picked edges of the matching. -/
def picked (p : PairMask I) : Fin n → Prop :=
  let u := flags s t p
  fun e => (u e.castSucc).1 (s e) ∧ (u e.castSucc).2 (t e)

lemma picked_gates [Finite I] :
    Gates (picked s t) (256 * n) := by
  unfold picked flags
  wire; oom

/-- The scan clears an endpoint only when the other endpoint is active too. -/
private lemma clear_iff (a : I → Prop) (i j : I) (b : Prop) :
    writeAt j a (a j ∧ ¬ b) i ↔ a i ∧ ¬ ((a j ∧ b) ∧ j = i) := by
  by_cases h : j = i
  · subst j
    simp only [writeAt, ite_true]
    tauto
  · simp [writeAt, h, Ne.symm h]

/-- Both endpoints remain free until the first selected edge touching either one. -/
private lemma free_iff (p : PairMask I) (i j : I) (k : Fin (n + 1)) :
    ((flags s t p k).1 i ∧ (flags s t p k).2 j) ↔
      p.1 i ∧ p.2 j ∧ ∀ f, picked s t p f → s f = i ∨ t f = j → k.val ≤ f.val := by
  induction k using Fin.induction with
  | zero => simp [flags, run_zero]
  | succ e ih =>
    have step :
        ((flags s t p e.succ).1 i ∧ (flags s t p e.succ).2 j) ↔
          ((flags s t p e.castSucc).1 i ∧ (flags s t p e.castSucc).2 j) ∧
          ¬ (picked s t p e ∧ (s e = i ∨ t e = j)) := by
      simp only [flags, run_succ, clear_iff, picked]
      tauto
    rw [step, ih, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨⟨a, b, first⟩, unused⟩
      refine ⟨a, b, fun f h touch => ?_⟩
      change e.val < f.val
      apply lt_of_le_of_ne (first f h touch)
      intro eq
      cases Fin.ext eq
      exact unused ⟨h, touch⟩
    · rintro ⟨a, b, first⟩
      exact ⟨⟨a, b, fun f h touch => Nat.le_of_succ_le (first f h touch)⟩,
        fun ⟨h, touch⟩ => (Nat.lt_irrefl _) (first e h touch)⟩

end Greedy

open Greedy

private lemma greedy_ok [Finite I] (s t : Fin (richSize I) → I)
    (hr : Rich fun e => (s e, t e)) (p : PairMask I) (hp : pop p.1 = pop p.2) :
    Almost (edge s t (picked s t p)) p := by
  let r := edge s t (picked s t p)
  have first {e} (h : picked s t p e) := (free_iff s t p (s e) (t e) e.castSucc).mp h
  have M : r.Matching := by
    constructor
    · rintro i j j' ⟨e, h, rfl, rfl⟩ ⟨f, g, eq, rfl⟩
      apply congrArg t
      exact le_antisymm ((first h).2.2 f g (.inl eq))
        ((first g).2.2 e h (.inl eq.symm))
    · rintro i i' j ⟨e, h, rfl, rfl⟩ ⟨f, g, rfl, eq⟩
      apply congrArg s
      exact le_antisymm ((first h).2.2 f g (.inr eq))
        ((first g).2.2 e h (.inr eq.symm))
  have ha : r.dom ≤ p.1 := by
    rintro _ ⟨_, e, h, rfl, _⟩
    exact (first h).1
  have hb : r.ran ≤ p.2 := by
    rintro _ ⟨_, e, h, _, rfl⟩
    exact (first h).2.1
  have eq : pop (fun i => p.1 i ∧ ¬ r.dom i) = pop (fun j => p.2 j ∧ ¬ r.ran j) := by
    have := pop_sdiff_add ha
    have := pop_sdiff_add hb
    have := M.pop
    omega
  refine ⟨M, ha, hb, eq, ?_⟩
  change pop (fun i => p.1 i ∧ ¬ r.dom i) ≤ _
  by_contra! big
  -- An edge between two missed endpoints would have been selected.
  obtain ⟨e, ⟨a, c⟩, ⟨b, d⟩⟩ := hr _ _ big (big.trans_eq eq)
  apply c
  refine ⟨t e, e, (free_iff s t p _ _ e.castSucc).mpr ⟨a, b, ?_⟩, rfl, rfl⟩
  rintro f h (eq | eq)
  · exact (c ⟨_, f, h, eq, rfl⟩).elim
  · exact (d ⟨_, f, h, rfl, eq⟩).elim

/-- A fabric and circuit for almost matching masks. -/
lemma greedy [Finite I] :
    ∃ (f : Fabric I I) (pick : PairMask I → f.Knob),
      f.toll ≤ 2 ^ shield 108 * Nat.card I ∧
      Gates pick (2 ^ shield 108 * Nat.card I) ∧
      ∀ p, pop p.1 = pop p.2 → Almost (f.get (pick p)) p := by
  obtain ⟨edges, h⟩ := rich_exists (I := I)
  let s e := (edges e).1
  let t e := (edges e).2
  exact ⟨.edges s t, picked s t, by oom, (picked_gates s t).le (by oom), greedy_ok s t h⟩

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
