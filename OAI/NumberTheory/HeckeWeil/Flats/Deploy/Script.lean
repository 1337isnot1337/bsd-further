/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.TaskSpec

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open scoped Classical
open Finset

namespace Scale

variable (c : Scale)

-- A worker acts on `bankCount` banks in parallel, each a flat shelf
-- of `bankLen` chunks plus a script (sparse list of jobs).
@[oom_hint] def bankLen := 2 * c.maxInputs
@[oom_hint] def bankCount := c.pageCount * c.T / c.maxInputs + 1
@[oom_inline] abbrev Bank := Fin c.bankCount
@[oom_inline] abbrev Position := Fin c.bankLen
@[oom_inline] abbrev ReadAt := c.Position × Fin c.q
@[oom_inline] abbrev Shelf := c.ReadAt → Bool
@[oom_inline] abbrev Saved := c.TaskState × SignType
@[oom_inline] abbrev Script := c.Position → Option (c.Size × c.TaskKey)

variable {c}

namespace Script

-- Each job specifies chunk count via `Size`, starting at its position.
-- We give a semantics for *any* script, not requiring non-overlap etc.
def itemSize (i : Option (c.Size × c.TaskKey)) : ℕ :=
  i.elim 0 (fun p => p.1.val + 1)

def fits (s : c.Script) : Prop :=
  (∑ j, itemSize (s j)) ≤ c.bankLen

def move (j : c.Position) (i : c.Size) : c.Position :=
  if h : j.val + i.val < c.bankLen then ⟨_, h⟩ else j

def input (j : c.Position) (a : c.Size) (x : c.Shelf) : c.Size → Bits c.q :=
  fun i k => if i ≤ a then x (move j i, k) else false

def itemSign (d : c.Dictionary) (x : c.Shelf) (j : c.Position)
    (i : Option (c.Size × c.TaskKey)) : SignType :=
  i.elim 1 (fun p => (d p.1 p.2).eval (p.1.val + 1) (input j p.1 x))

/-- Result of executing the script. -/
def value (s : c.Script) (d : c.Dictionary) (x : c.Shelf) :=
  ∏ j, itemSign d x j (s j)

end Script

namespace Micro

def someRead : c.ReadAt := (⟨0, by oom⟩, ⟨0, by oom⟩)

/-- Each step may inspect one input bit. -/
structure BitOp (c : Scale) where
  ask : c.Saved → c.ReadAt
  act : c.Shelf → c.Saved → c.Saved
  congr (x y u) : x (ask u) = y (ask u) → act x u = act y u

def pureOp (f : c.Saved → c.Saved) : BitOp c :=
  ⟨fun _ => someRead, fun _ => f, by intros; rfl⟩

abbrev Program (c : Scale) := ℕ → BitOp c

def state (p : Program c) (x : c.Shelf) (u : c.Saved) : ℕ → c.Saved
  | 0 => u
  | t + 1 => (p t).act x (state p x u t)

/-- Run a finite list of operations, then idle for the rest of the time. -/
def padded (ops : List (BitOp c)) : Program c :=
  fun i => ops[i]?.getD (pureOp id)

def execute (ops : List (BitOp c)) (x : c.Shelf) (u : c.Saved) :=
  ops.foldl (fun v op => op.act x v) u

lemma execute_append (l r : List (BitOp c)) (x : c.Shelf) (u : c.Saved) :
    execute (l ++ r) x u = execute r x (execute l x u) :=
  List.foldl_append

lemma state_padded (ops : List (BitOp c)) (x : c.Shelf) (u : c.Saved) (n : ℕ) :
    state (padded ops) x u n = execute (ops.take n) x u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, ih, List.take_add_one]
    unfold execute padded
    rw [List.foldl_append]
    cases ops[n]? <;> rfl

open Script

def jobStep (p : c.Processor) (j : c.Position) (a : c.Size) : BitOp c where
  ask u := (p.query u.1).elim someRead (fun b => (move j b.1, b.2))
  act x u := (p.run (input j a x) u.1, u.2)
  congr x y u := by
    unfold Processor.run
    cases p.query u.1 <;> simp only [Option.elim_none, Option.elim_some, input]
    · intro; trivial
    · intro e; rw [e]

/-- Start the processor, read at most one bit per step, then tally its sign. -/
def item (d : c.Dictionary) (j : c.Position) : Option (c.Size × c.TaskKey) → List (BitOp c)
  | none => []
  | some (a, k) =>
    let p := d a k
    [pureOp (fun u => (p.start, u.2))] ++
      List.replicate (8 * (a.val + 1) * c.q) (jobStep p j a) ++
      [pureOp (fun u => (u.1, u.2 * p.finish u.1))]

lemma item_spec (d : c.Dictionary) (j : c.Position) (i : Option (c.Size × c.TaskKey)) :
    (item d j i).length ≤ 10 * itemSize i * c.q ∧
    ∀ x u, (execute (item d j i) x u).2 = u.2 * itemSign d x j i := by
  rcases i with _ | ⟨a, k⟩
  · simp [item, execute, itemSign]
  constructor
  · simp only [item, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, itemSize, Option.elim_some]
    have : 1 ≤ (a.val + 1) * c.q := by oom
    rw [mul_assoc, mul_assoc]
    omega
  · intro x u
    let p := d a k
    have steps (m) (v : c.TaskState) :
        execute (List.replicate m (jobStep p j a)) x (v, u.2) =
          ((p.run (input j a x))^[m] v, u.2) := by
      induction m generalizing v with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply]
        exact ih (p.run (input j a x) v)
    rw [item, execute_append, execute_append]
    have start : execute [pureOp (c := c) (fun v => (p.start, v.2))] x u =
        (p.start, u.2) := rfl
    rw [start, steps]
    rfl

/-- Concatenation adds the running times and multiplies the signs. -/
lemma script (s : c.Script) (d : c.Dictionary) (js : List c.Position) :
    let ops := js.flatMap (fun j => item d j (s j))
    ops.length ≤ 10 * (js.map (fun j => itemSize (s j))).sum * c.q ∧
    ∀ x u, (execute ops x u).2 = u.2 * (js.map (fun j => itemSign d x j (s j))).prod := by
  induction js with
  | nil => simp [execute]
  | cons j js ih =>
    obtain ⟨cost, sign⟩ := item_spec d j (s j)
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.prod_cons]
    constructor
    · rw [List.length_append, mul_add, add_mul]
      exact Nat.add_le_add cost ih.1
    · intro x u
      rw [execute_append, ih.2, sign, mul_assoc]

def clean : c.Saved := (fun _ => false, 1)

/-- Every fitting script can be executed in the allotted time. -/
lemma findProgram {n : ℕ} (d : c.Dictionary) (hn : 10 * c.bankLen * c.q ≤ n) :
    ∃ b : c.Script → Program c, ∀ s, fits s → ∀ x, (state (b s) x clean n).2 = s.value d x := by
  let ops (s : c.Script) := univ.toList.flatMap (fun j => item d j (s j))
  refine ⟨fun s => padded (ops s), fun s h x => ?_⟩
  obtain ⟨cost, sign⟩ := script s d univ.toList
  rw [Finset.sum_map_toList] at cost
  have bound : (ops s).length ≤ n :=
    cost.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)).trans hn)
  rw [state_padded, List.take_of_length_le bound]
  simpa [clean, value] using sign x clean

end OAI.NumberTheory.HeckeWeil.Flats.Scale.Micro
