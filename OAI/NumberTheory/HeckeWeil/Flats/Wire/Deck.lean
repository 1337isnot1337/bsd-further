/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

abbrev Signals (σ : Type) := Set (σ → Bool)
abbrev Moves (σ : Type) := Set (σ → σ)

/-- What signals are initially available; what moves are allowed. -/
structure Deck (σ : Type) where
  wires : Signals σ
  moves : Moves σ := ∅

variable {σ τ : Type} {S T U : Signals σ} {M : Moves σ} {k l : ℕ}

def Signals.free (S : Signals σ) : Signals σ := S ∪ Set.range fun b _ => b

def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ := (· ∘ f) '' S

lemma Signals.free_mono (h : S ⊆ T.free) : S.free ⊆ T.free :=
  Set.union_subset h Set.subset_union_right

lemma Signals.pull_free (f : τ → σ) : (S.pull f).free = S.free.pull f := by
  simp only [pull, free, Set.image_union, ← Set.range_comp]; rfl

/-- Operation to derive one new signal: a binary Boolean function or a move. -/
inductive Op (M : Moves σ) (S : Signals σ) : (σ → Bool) → Prop
  | compute (f : Bool → Bool → Bool) {x y} (hx : x ∈ S.free) (hy : y ∈ S.free)
    : Op M S (fun s => f (x s) (y s))
  | shift {f x} (hf : f ∈ M) (hx : x ∈ S.free) : Op M S (x ∘ f)

/-- Can derive all signals in T from S for cost ≤ k, given moves M. -/
inductive Makes (M : Moves σ) : Signals σ → Signals σ → ℕ → Prop
  | free {S T : Signals σ} {k : ℕ} (h : T ⊆ S.free) : Makes M S T k
  | step {S T : Signals σ} {k : ℕ} {z} (hz : Op M S z) (more : Makes M (insert z S) T k)
    : Makes M S T (k + 1)

namespace Makes

lemma sub (h : T ⊆ S) : Makes M S T k := .free (fun _ ht => .inl (h ht))

lemma of_op {z} (hz : Op M S z) : Makes M S {z} 1 :=
  .step hz (.sub (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))

/-- Reindex a derivation when each move lifts along f and the new free inputs
supply the old ones after reindexing. Carry any spare budget to the free case. -/
private lemma pullFrom (h : Makes M S T k) (f : τ → σ) {N : Moves τ} {V : Signals τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, m ∘ f = f ∘ n)
    (inputs : S.free.pull f ⊆ V.free) (extra : ℕ) :
    Makes N V (T.pull f) (k + extra) := by
  induction h generalizing V with
  | free hh => exact .free (Set.Subset.trans (Set.image_mono hh) inputs)
  | @step S T k z hz _ ih =>
    rw [Nat.add_right_comm]
    apply step (z := z ∘ f)
    · have hp {x} (hx : x ∈ S.free) : x ∘ f ∈ V.free := inputs ⟨x, hx, rfl⟩
      cases hz with
      | compute g hx hy => exact .compute g (hp hx) (hp hy)
      | shift hm hx =>
        obtain ⟨n, hn, hc⟩ := hf _ hm
        rw [Function.comp_assoc, hc]
        exact .shift hn (hp hx)
    · apply ih
      simp only [Signals.free, Set.insert_union, Signals.pull, Set.image_insert_eq]
      exact Set.insert_subset_insert inputs

-- With the identity reindexing we can enlarge the inputs and the budget together.
private lemma mono (h : Makes M S T k) (hSU : S ⊆ U.free) (hkl : k ≤ l) :
    Makes M U T l := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hkl
  have pull_id (A : Signals σ) : A.pull id = A := Set.image_id A
  rw [← pull_id T]
  refine h.pullFrom id (fun m hm => ⟨m, hm, rfl⟩) ?_ extra
  rw [pull_id]
  exact Signals.free_mono hSU

lemma le (h : Makes M S T k) (hkl : k ≤ l) : Makes M S T l :=
  h.mono Set.subset_union_left hkl

lemma input (h : Makes M S T k) (hSU : S ⊆ U.free) : Makes M U T k :=
  h.mono hSU le_rfl

lemma weaken (h : Makes M S T k) (hSU : S ⊆ U) : Makes M U T k :=
  h.input (fun _ hs => .inl (hSU hs))

lemma bind (h : Makes M S T k) (g : Makes M (S ∪ T) U l) :
    Makes M S U (k + l) := by
  induction h with
  | free hh =>
    exact g.mono (Set.union_subset Set.subset_union_left hh) (Nat.le_add_left ..)
  | step hz _ ih =>
    rw [Nat.add_right_comm]
    exact .step hz (ih (g.weaken (Set.union_subset_union_left _ (Set.subset_insert ..))))

lemma trans (h : Makes M S T k) (g : Makes M T U l) : Makes M S U (k + l) :=
  h.bind (g.weaken Set.subset_union_right)

-- After a circuit finishes, selecting outputs or retaining inputs costs no gates.
lemma output (h : Makes M S T k) (hUT : U ⊆ T.free) : Makes M S U k :=
  h.trans (.free (k := 0) hUT)

lemma restrict (h : Makes M S T k) (hUT : U ⊆ T) : Makes M S U k :=
  h.trans (.sub (k := 0) hUT)

lemma pass (h : Makes M S T k) (hUS : U ⊆ S) :
    Makes M S (U ∪ T) k :=
  h.bind (.sub (k := 0) (Set.union_subset_union_left _ hUS))

lemma union (h : Makes M S T k) (g : Makes M S U l) :
    Makes M S (T ∪ U) (k + l) :=
  h.bind ((g.weaken Set.subset_union_left).pass Set.subset_union_right)

lemma iUnion {ι : Type} [Fintype ι] {A : ι → Signals σ} {c : ι → ℕ}
    (h : ∀ i, Makes M S (A i) (c i)) :
    Makes M S (⋃ i, A i) (∑ i, c i) := by
  classical
  suffices ∀ s : Finset ι, Makes M S (⋃ i ∈ s, A i) (∑ i ∈ s, c i) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using sub (M := M) (k := 0) (Set.empty_subset S)
  | @insert i s his ih => simpa [his] using (h i).union ih

/-- Reindex the situations. -/
lemma pull (h : Makes M S T k) (f : τ → σ) {N : Moves τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, m ∘ f = f ∘ n) :
    Makes N (S.pull f) (T.pull f) k :=
  h.pullFrom f hf (Signals.pull_free f).ge 0

/-- Conversely, replay a derivation over more inputs, obtaining signals extending
those from the previous derivation. -/
lemma extend (h : Makes M S T k) (f : σ → τ) {U : Signals τ} {N : Moves τ}
    (hf : ∀ m ∈ M, ∃ n ∈ N, n ∘ f = f ∘ m) (hS : S ⊆ U.pull f) :
    ∃ V, Makes N U V k ∧ T ⊆ V.pull f := by
  replace hS : S.free ⊆ U.free.pull f := by
    rw [← Signals.pull_free]; exact Set.union_subset_union_left _ hS
  induction h generalizing U with
  | free hh => exact ⟨_, .free (Set.Subset.refl _), hh.trans hS⟩
  | @step S T k z hz _ ih =>
    have he : ∃ w, Op N U w ∧ w ∘ f = z := by
      cases hz with
      | compute g hx hy =>
        obtain ⟨_, hu, rfl⟩ := hS hx
        obtain ⟨_, hv, rfl⟩ := hS hy
        exact ⟨_, .compute g hu hv, rfl⟩
      | shift hm hx =>
        obtain ⟨_, hu, rfl⟩ := hS hx
        obtain ⟨_, hn, hc⟩ := hf _ hm
        exact ⟨_, .shift hn hu, by rw [Function.comp_assoc, hc]; rfl⟩
    obtain ⟨w, hw, rfl⟩ := he
    obtain ⟨V, hV, hT⟩ := ih (U := insert w U) (by
      simp only [Signals.free, Set.insert_union, Signals.pull, Set.image_insert_eq]
      exact Set.insert_subset_insert hS)
    exact ⟨V, .step hw hV, hT⟩

lemma zero (h : Makes M S T 0) : T ⊆ S.free := by
  cases h; assumption

end Makes

/-- Encoding of the interface of a circuit. -/
class Bus (α : Type) where
  Pin : Type
  send : α → Pin → Bool
  inj : Function.Injective send

export Bus (Pin send)

/-- Bit width of an encoding (assuming finitely many pins). -/
def width (α : Type) [Bus α] : ℕ := Nat.card (Pin α)

variable {α β : Type} [Bus α] [Bus β] {D : Deck σ} {x : σ → α} {y : σ → β}

lemma Bus.card (α : Type) [Bus α] [Finite (Pin α)] : Nat.card α ≤ 2 ^ width α :=
  (Nat.card_le_card_of_injective _ (Bus.inj (α := α))).trans
    (by rw [Nat.card_fun, Oom.card_bool]; rfl)

lemma Bus.finite (α : Type) [Bus α] [Finite (Pin α)] : Finite α :=
  Finite.of_injective _ (Bus.inj (α := α))

def signals (x : σ → α) : Signals σ := Set.range (fun i s => send (x s) i)

lemma signals_pull (x : σ → α) (f : τ → σ) :
    (signals x).pull f = signals (x ∘ f) :=
  by unfold signals Signals.pull; rw [← Set.range_comp]; rfl

def Deck.src (x : σ → α) : Deck σ := { wires := signals x }

def Deck.own (α : Type) [Bus α] := Deck.src (@id α)

def Deck.add (D : Deck σ) (x : σ → α) : Deck σ := { D with wires := D.wires ∪ signals x }

def Deck.pull (D : Deck σ) (f : τ → σ) : Deck τ := { wires := D.wires.pull f }

/-- Cost of deriving the tuple x of signals. -/
def Cost (D : Deck σ) (x : σ → α) (k : ℕ) : Prop := Makes D.moves D.wires (signals x) k

/-- Gate count bound for implementing f. -/
def Gates (f : α → β) (k : ℕ) := Cost (.own α) f k

namespace Cost

lemma makes (h : Cost D x k) : Makes D.moves D.wires (signals x) k := h

lemma le (h : Cost D x k) (hkl : k ≤ l) : Cost D x l :=
  h.makes.le hkl

lemma const (D : Deck σ) (a : α) : Cost D (fun _ => a) 0 :=
  Makes.free (Set.range_subset_iff.mpr fun i => .inr ⟨send a i, rfl⟩)

lemma bind (h : Cost D x k) (g : Cost (D.add x) y l) : Cost D y (k + l) :=
  h.makes.bind g

lemma map {f : α → β} (h : Cost D x k) (g : Gates f l) :
    Cost D (fun s => f (x s)) (k + l) := by
  have hp : Makes D.moves ((signals id).pull x) ((signals f).pull x) l :=
    Makes.pull g x (fun _ hm => hm.elim)
  rw [signals_pull, signals_pull] at hp
  exact h.makes.trans hp

lemma src (x : σ → α) : Cost (.src x) x 0 :=
  Makes.sub (Set.Subset.refl _)

lemma own (α : Type) [Bus α] : Cost (.own α) id 0 := src _

lemma last (D : Deck σ) (x : σ → α) : Cost (D.add x) x 0 :=
  Makes.sub Set.subset_union_right

lemma weaken (h : Cost D x k) (y : σ → β) : Cost (D.add y) x k :=
  h.makes.weaken Set.subset_union_left

lemma pull_zero (h : Cost D x 0) (f : τ → σ) :
    Cost (D.pull f) (fun t => x (f t)) 0 := by
  apply Makes.free
  change signals (x ∘ f) ⊆ (D.wires.pull f).free
  rw [← signals_pull, Signals.pull_free]
  exact Set.image_mono h.makes.zero

lemma extend {f : τ → σ} {z : τ → α} (h : Cost (D.pull f) z k) :
    ∃ S, Makes D.moves D.wires S k ∧ signals z ⊆ S.pull f :=
  h.makes.extend f (fun _ hm => hm.elim) (Set.Subset.refl _)

lemma congr (h : Cost D x k) {x' : σ → α} (he : ∀ s, x s = x' s) :
    Cost D x' k := funext he ▸ h

end Cost

lemma Gates.le {f : α → β} (h : Gates f k) (hkl : k ≤ l) : Gates f l :=
  Cost.le h hkl

lemma Gates.congr {f f' : α → β} (h : Gates f k) (he : ∀ a, f a = f' a) :
    Gates f' k := Cost.congr h he

section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Bus (A i)]

instance : Bus (∀ i, A i) where
  Pin := Σ i, Pin (A i)
  send f p := send (f p.1) p.2
  inj _ _ h := funext fun i => Bus.inj <| funext fun j => congrFun h ⟨i, j⟩

instance [Finite ι] [∀ i, Finite (Pin (A i))] : Finite (Pin (∀ i, A i)) :=
  inferInstanceAs (Finite (Σ i, Pin (A i)))

lemma Cost.eval {x : σ → ∀ i, A i} (h : Cost D x k) (i : ι) :
    Cost D (fun s => x s i) k :=
  h.makes.restrict (Set.range_subset_iff.mpr fun j => ⟨⟨i, j⟩, rfl⟩)

/-- Finite sum with only a Finite assumption. -/
@[oom_hint]
def tally [Finite ι] (f : ι → ℕ) : ℕ :=
  letI := Fintype.ofFinite ι
  ∑ i, f i

lemma tally_eq [Fintype ι] (f : ι → ℕ) : tally f = ∑ i, f i := by
  unfold tally; rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]

lemma Cost.pi [Fintype ι] {x : σ → ∀ i, A i} {ks : ι → ℕ}
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D x (∑ i, ks i) :=
  (Makes.iUnion (fun i => (h i).makes)).restrict
    (Set.range_subset_iff.mpr fun p => Set.mem_iUnion.mpr ⟨p.1, p.2, rfl⟩)

lemma Cost.pi' [Finite ι] (x : σ → ∀ i, A i) (ks : ι → ℕ)
    (h : ∀ i, Cost D (fun s => x s i) (ks i)) :
    Cost D x (tally ks) :=
  letI := Fintype.ofFinite ι
  pi h

@[oom_hint] lemma width_pi [Finite ι] [∀ i, Finite (Pin (A i))] :
    width (∀ i, A i) = tally fun i => width (A i) := by
  cases nonempty_fintype ι
  let := fun i => Fintype.ofFinite (Pin (A i))
  change Nat.card (Σ i, Pin (A i)) = _
  simp [tally_eq, width, Nat.card_eq_fintype_card]

@[oom_hint] lemma width_fun [Finite ι] [Finite (Pin α)] :
    width (ι → α) = Nat.card ι * width α := by
  cases nonempty_fintype ι
  simp [width_pi, tally_eq, Nat.card_eq_fintype_card]

end Pi

instance : Bus (α × β) where
  Pin := Pin α ⊕ Pin β
  send x := Sum.elim (send x.1) (send x.2)
  inj _ _ h :=
    Prod.ext (Bus.inj (funext fun i => congrFun h (.inl i)))
      (Bus.inj (funext fun j => congrFun h (.inr j)))

instance [Finite (Pin α)] [Finite (Pin β)] : Finite (Pin (α × β)) :=
  inferInstanceAs (Finite (Pin α ⊕ Pin β))

@[oom_hint] lemma width_prod [Finite (Pin α)] [Finite (Pin β)] :
    width (α × β) = width α + width β :=
  Nat.card_sum

lemma Cost.pair (h : Cost D x k) (g : Cost D y l) :
    Cost D (fun s => (x s, y s)) (k + l) :=
  (h.makes.union g.makes).restrict (Set.range_subset_iff.mpr fun
    | .inl i => .inl ⟨i, rfl⟩
    | .inr j => .inr ⟨j, rfl⟩)

lemma Cost.fst {z : σ → α × β} (h : Cost D z k) :
    Cost D (fun s => (z s).1) k :=
  h.makes.restrict (Set.range_subset_iff.mpr fun i => ⟨Sum.inl i, rfl⟩)

lemma Cost.snd {z : σ → α × β} (h : Cost D z k) :
    Cost D (fun s => (z s).2) k :=
  h.makes.restrict (Set.range_subset_iff.mpr fun j => ⟨Sum.inr j, rfl⟩)

end OAI.NumberTheory.HeckeWeil.Flats
