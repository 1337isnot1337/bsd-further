/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Chart extension by central splittings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

/-! Adjoin to an event chart a family of pairs of complementary cuts:
* new complementary cuts opposite some existing cuts;
* also new cuts with prescribed local intersection numbers (forming a chain),
  with complements.

Assume the pairs split all existing cuts as well as each other.

Used to incorporate band prefixes (chain case) and suffixes, and reverse labels
on the axes as complements of existing prefixes.
-/

section Split

variable {L : Type*} [Lattice L] {a b x y z : L}

/-- Split as join of parts inside a pair. -/
def Split (a b x : L) : Prop := x ≤ (x ⊓ a) ⊔ (x ⊓ b)

namespace Split

lemma eq (h : Split a b x) : x = (x ⊓ a) ⊔ (x ⊓ b) :=
  le_antisymm h (sup_le inf_le_left inf_le_left)

lemma le (h : Split a b x) : x ≤ a ⊔ b :=
  h.eq.le.trans (sup_le_sup inf_le_right inf_le_right)

lemma symm (h : Split a b x) : Split b a x := by
  rw [Split, sup_comm]
  exact h

lemma left (h : x ≤ a) : Split a b x :=
  (le_inf le_rfl h).trans le_sup_left

lemma right (h : x ≤ b) : Split a b x :=
  (le_inf le_rfl h).trans le_sup_right

lemma sup (hx : Split a b x) (hy : Split a b y) : Split a b (x ⊔ y) :=
  sup_le
    (hx.eq.le.trans (by gcongr <;> exact le_sup_left))
    (hy.eq.le.trans (by gcongr <;> exact le_sup_right))

variable [IsModularLattice L]

lemma of_le_sup (h : x ≤ (x ⊓ a) ⊔ b) : Split a b x := by
  rw [Split, inf_comm x b, ← sup_inf_assoc_of_le b inf_le_left]
  exact le_inf h le_rfl

lemma of_sub (h : Split a b x) (hle : y ≤ x) (inc : x ⊓ a ≤ y) :
    Split a b y :=
  of_le_sup <| hle.trans <| h.eq.le.trans <|
    sup_le_sup (le_inf inc inf_le_right) inf_le_right

lemma above (h : a ≤ x) (hle : x ≤ a ⊔ b) : Split a b x :=
  of_le_sup <| hle.trans <| sup_le_sup (le_inf h le_rfl) le_rfl

/-- Helper for splitting an arbitrary downset by its threshold trace. -/
lemma trace (hy : Split a b y) (hay : y ⊓ a ≤ x)
    (hx : x = (x ⊓ a) ⊔ (x ⊓ y)) : Split a b x := by
  rw [hx]
  exact (left inf_le_right).sup (of_sub hy inf_le_right (le_inf hay inf_le_left))

lemma of_proj (h : x ≤ a ⊔ b) (p : (x ⊔ b) ⊓ a ≤ x) :
    Split a b x := by
  refine of_le_sup <| calc
    x ≤ (x ⊔ b) ⊓ (a ⊔ b) := le_inf le_sup_left h
    _ ≤ _ := by
      rw [← inf_sup_assoc_of_le a le_sup_right]
      exact sup_le_sup (le_inf p inf_le_right) le_rfl

variable [OrderBot L]

lemma proj_pair (d : Disjoint a b) (hx : x ≤ a) (hy : y ≤ b) :
    (x ⊔ y) ⊓ a = x := by
  rw [sup_inf_assoc_of_le _ hx, (d.symm.mono_left hy).eq_bot, sup_bot_eq]

lemma proj (hx : Split a b x) (d : Disjoint a b) : (x ⊔ b) ⊓ a ≤ x := by
  conv_lhs => rw [hx.eq]
  rw [sup_assoc, sup_eq_right.mpr (inf_le_right (a := x) (b := b)), proj_pair d inf_le_right le_rfl]
  exact inf_le_left

lemma inf (hx : Split a b x) (hy : Split a b y) (d : Disjoint a b) :
    Split a b (x ⊓ y) :=
  of_proj (inf_le_left.trans hx.le)
    (le_inf ((inf_le_inf (sup_le_sup inf_le_left le_rfl) le_rfl).trans (hx.proj d))
      ((inf_le_inf (sup_le_sup inf_le_right le_rfl) le_rfl).trans (hy.proj d)))

lemma proj_sup (hx : Split a b x) (hy : Split a b y) (d : Disjoint a b) :
    (x ⊔ y) ⊓ a = (x ⊓ a) ⊔ (y ⊓ a) := by
  conv_lhs => rw [hx.eq, hy.eq, sup_sup_sup_comm]
  exact proj_pair d (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

end Split

end Split

open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {Ω L : Type*} [MeasurableSpace Ω] [RankLat L] {μ : Measure Ω}

lemma len_sup_disjoint {a b : L} (d : Disjoint a b) : len (a ⊔ b) = len a + len b := by
  rw [← len_val, d.eq_bot, len_bot, zero_add]

lemma split_of_len {a b x : L} (d : Disjoint a b)
    (h : len x ≤ len (x ⊓ a) + len (x ⊓ b)) : Split a b x := by
  have le : (x ⊓ a) ⊔ (x ⊓ b) ≤ x := sup_le inf_le_left inf_le_left
  refine (eq_of_len le ?_).ge
  rwa [len_sup_disjoint (d.mono inf_le_right inf_le_right)]

/--
Family to adjoin. Require exact set disjointness for complementary events;
the events can be adjusted later by chart completion.
-/
structure Requests (C : Prechart L μ) (ι : Type*) where
  e : ι → Set Ω
  left : ι → L
  right : ι → L
  measurable (i) : NullMeasurableSet (e i) μ
  disjoint (i) : Disjoint (left i) (right i)
  cover (i) : left i ⊔ right i = C.hi
  split_left (i j) : Split (left i) (right i) (left j)
  split_right (i j) : Split (left i) (right i) (right j)
  split_root {s x} (i) : C.Has s x → Split (left i) (right i) x
  len_root {s x} (i) : C.Has s x → len (x ⊓ left i) = C.scale * μ.real (s ∩ e i)
  chain (i j)
    : C.Has (e i) (left i) ∨ C.Has (e j) (left j) ∨ ((e i ⊆ e j) ∧ left i ≤ left j)
      ∨ ((e j ⊆ e i) ∧ left j ≤ left i)

namespace Requests

variable {C : Prechart L μ} {ι : Type*}

section
variable (R : Requests C ι)

private abbrev P (i : ι) := (R.e i, R.left i)
private abbrev Q (i : ι) := ((R.e i)ᶜ, R.right i)

private lemma pq_disjoint (i : ι) : Disjoint (R.P i) (R.Q i) := by
  rw [disjoint_iff]
  exact Prod.ext (disjoint_compl_right.eq_bot) (R.disjoint i).eq_bot

private lemma pq_cover (i : ι) : R.P i ⊔ R.Q i = (univ, C.hi) :=
  Prod.ext (union_compl_self _) (R.cover i)

private lemma splits_of (i : ι) {x : Set Ω × L} (h : Split (R.left i) (R.right i) x.2) :
    Split (R.P i) (R.Q i) x :=
  ⟨by
    change x.1 ≤ (x.1 ⊓ R.e i) ⊔ (x.1 ⊓ (R.e i)ᶜ)
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq], h⟩

private lemma splits_P (i j : ι) : Split (R.P i) (R.Q i) (R.P j) :=
  R.splits_of i (R.split_left i j)

private lemma splits_Q (i j : ι) : Split (R.P i) (R.Q i) (R.Q j) :=
  R.splits_of i (R.split_right i j)

private def error (_R : Requests C ι) (x : Set Ω × L) : ℝ := len x.2 - C.scale * μ.real x.1

local instance prodMod
    {A B : Type*} [Lattice A] [Lattice B] [IsModularLattice A] [IsModularLattice B]
    : IsModularLattice (A × B) := by
  rw [isModularLattice_iff_inf_sup_inf_assoc]
  intros
  exact Prod.ext IsModularLattice.inf_sup_inf_assoc IsModularLattice.inf_sup_inf_assoc

private lemma balance [IsFiniteMeasure μ] (i : ι) {x : Set Ω × L}
    (hs : Split (R.P i) (R.Q i) x) :
    R.error x = R.error (x ⊓ R.P i) + R.error (x ⊓ R.Q i) := by
  have split : Split (R.left i) (R.right i) x.2 := hs.2
  unfold error
  rw [split.eq, len_sup_disjoint ((R.disjoint i).mono inf_le_right inf_le_right),
    ← measureReal_inter_add_sdiff₀ (R.measurable i) (measure_ne_top μ x.1),
    mul_add, add_sub_add_comm]
  rfl

/-- A pair comes from the old chart or from pasting two earlier pairs
along a requested splitting. Only the two restrictions need to agree. -/
private inductive Piece : Set Ω × L → Prop
  | root {x : Set Ω × L} (hx : C.Has x.1 x.2) : Piece x
  | paste {x y z : Set Ω × L} (i : ι) (hm : NullMeasurableSet x.1 μ)
      (hs : ∀ j, Split (R.P j) (R.Q j) x)
      (hy : Piece y) (hz : Piece z)
      (ey : x ⊓ R.P i = y ⊓ R.P i) (ez : x ⊓ R.Q i = z ⊓ R.Q i) : Piece x

variable {R} {x y : Set Ω × L}

private lemma Piece.meas (h : R.Piece x) : NullMeasurableSet x.1 μ := by
  cases h with
  | root hx => exact C.nullMeasurable hx
  | paste _ hm => exact hm

private lemma Piece.splits (h : R.Piece x) (i : ι) : Split (R.P i) (R.Q i) x := by
  cases h with
  | root hx => exact R.splits_of i (R.split_root i hx)
  | paste _ _ hs => exact hs i

/-- Take a join and a meet one piece at a time. -/
private lemma Piece.extend (hx : R.Piece x) (hy : R.Piece y)
    (base : ∀ {p : Set Ω × L}, C.Has p.1 p.2 → R.Piece (p ⊔ y) ∧ R.Piece (p ⊓ y)) :
    R.Piece (x ⊔ y) ∧ R.Piece (x ⊓ y) := by
  induction hx with
  | root h => exact base h
  | paste i hm hs hp hq ep eq ip iq =>
    have d := R.pq_disjoint i
    constructor
    · refine .paste i (hm.union hy.meas) (fun j => (hs j).sup (hy.splits j)) ip.1 iq.1 ?_ ?_
      · rw [(hs i).proj_sup (hy.splits i) d, ep, (hp.splits i).proj_sup (hy.splits i) d]
      · rw [(hs i).symm.proj_sup (hy.splits i).symm d.symm, eq,
          (hq.splits i).symm.proj_sup (hy.splits i).symm d.symm]
    · refine .paste i (hm.inter hy.meas)
        (fun j => (hs j).inf (hy.splits j) (R.pq_disjoint j)) ip.2 iq.2 ?_ ?_
      · rw [inf_right_comm, ep, inf_right_comm]
      · rw [inf_right_comm, eq, inf_right_comm]

private lemma Piece.combine (hx : R.Piece x) (hy : R.Piece y) :
    R.Piece (x ⊔ y) ∧ R.Piece (x ⊓ y) := by
  refine hx.extend hy fun {p} h => ?_
  rw [sup_comm, inf_comm]
  exact hy.extend (.root h) fun k => ⟨.root (C.has_union k h), .root (C.has_inter k h)⟩

variable (R)

/-- Test the error after restricting to an old pair, optionally intersected
with a requested left side. The chain condition keeps these tests closed
under further left restrictions. -/
private def Test (x : Set Ω × L) : Prop :=
  C.Has x.1 x.2 ∨ ∃ (y : Set Ω × L) (i : ι), C.Has y.1 y.2 ∧ x = y ⊓ R.P i

private lemma restrict {x} (h : R.Test x) (i : ι) : R.Test (x ⊓ R.P i) := by
  rcases h with hx | ⟨y, j, hy, rfl⟩
  · exact .inr ⟨x, i, hx, rfl⟩
  rcases R.chain i j with hi | hj | le | le
  · exact .inr ⟨y ⊓ R.P i, j, C.has_inter hy hi, inf_right_comm ..⟩
  · exact .inr ⟨y ⊓ R.P j, i, C.has_inter hy hj, rfl⟩
  · exact .inr ⟨y, i, hy, by rw [inf_assoc, inf_of_le_right (show R.P i ≤ R.P j from le)]⟩
  · exact .inr ⟨y, j, hy, by rw [inf_assoc, inf_of_le_left (show R.P j ≤ R.P i from le)]⟩

variable [IsFiniteMeasure μ]

private lemma zero (lo : C.lo = ⊥) (hx : R.Piece x) (ht : R.Test y) :
    R.error (x ⊓ y) = 0 := by
  induction hx generalizing y with
  | root h =>
    rcases ht with hy | ⟨z, i, hz, rfl⟩
    · exact sub_eq_zero.mpr (by simpa [lo, len_bot] using C.len_eq (C.has_inter h hy))
    · rw [← inf_assoc]
      exact sub_eq_zero.mpr (R.len_root i (C.has_inter h hz))
  | paste i _ hs _ hq ep eq ip iq =>
    have sy : Split (R.P i) (R.Q i) y := by
      rcases ht with hy | ⟨z, j, hz, rfl⟩
      · exact R.splits_of i (R.split_root i hy)
      exact (R.splits_of i (R.split_root i hz)).inf (R.splits_P i j) (R.pq_disjoint i)
    have t := R.restrict ht i
    have a := iq ht
    rw [R.balance i ((hq.splits i).inf sy (R.pq_disjoint i)), inf_assoc, iq t, zero_add] at a
    rw [R.balance i ((hs i).inf sy (R.pq_disjoint i)), inf_right_comm _ y, ep,
      inf_right_comm _ y, eq, inf_right_comm _ (R.P i), inf_assoc, ip t, zero_add,
      inf_right_comm, a]

private lemma accurate (lo : C.lo = ⊥) (hx : R.Piece x) : R.error x = 0 := by
  have h := R.zero lo hx (show R.Test (univ, C.hi) from .inl C.univ)
  cases hx with
  | root hc => exact sub_eq_zero.mpr (by simpa [lo, len_bot] using C.len_eq hc)
  | paste i _ hs => rwa [inf_eq_left.mpr ((hs i).le.trans_eq (R.pq_cover i))] at h

theorem adjoin (lo : C.lo = ⊥)
    : ∃ D : Prechart L μ,
      D.lo = ⊥ ∧ D.hi = C.hi ∧ D.scale = C.scale ∧ (∀ ⦃s x⦄, C.Has s x → D.Has s x)
        ∧ ∀ i, D.Has (R.e i) (R.left i) ∧ D.Has (R.e i)ᶜ (R.right i) := by
  have top (i) : R.Piece (R.P i ⊔ R.Q i) := by rw [R.pq_cover]; exact .root C.univ
  have bot : R.Piece ⊥ := .root (show C.Has ∅ ⊥ by rw [← lo]; exact C.empty)
  refine ⟨{
    C with
    Has := fun s x => R.Piece (s, x)
    empty := .root C.empty
    univ := .root C.univ
    nullMeasurable := fun hx => hx.meas
    len_eq := fun hx => by
      rw [lo, len_bot, zero_add]
      exact sub_eq_zero.mp (R.accurate lo hx)
    has_union := fun hx hy => (hx.combine hy).1
    has_inter := fun hx hy => (hx.combine hy).2
  }, lo, rfl, rfl, fun _ _ hx => .root hx, fun i => ?_⟩
  constructor
  · refine Piece.paste (x := R.P i) i (R.measurable i) (fun j => R.splits_P j i) (top i) bot ?_ ?_
    · rw [inf_idem, inf_eq_right.mpr le_sup_left]
    · rw [(R.pq_disjoint i).eq_bot, bot_inf_eq]
  · refine Piece.paste (x := R.Q i) i (R.measurable i).compl (fun j => R.splits_Q j i) bot (top i) ?_ ?_
    · rw [(R.pq_disjoint i).symm.eq_bot, bot_inf_eq]
    · rw [inf_idem, inf_eq_right.mpr le_sup_right]

end

end Requests

end OAI.NumberTheory.BSD.RADCOM.Jet
