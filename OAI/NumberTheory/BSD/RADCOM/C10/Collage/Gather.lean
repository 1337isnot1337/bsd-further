/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Word
import Mathlib.Logic.Embedding.Basic

/-!
# Gather slot contexts

We gather a family of contexts with one displayed pin system P
into a context with P repeated across slots. The gather is by literal
sigma type, depending only on arbitrary fresh colors; it admits a
decomposition relative to *every* partition of the slots.

Later the resulting table inclusions will be independent of these
choices up to retagging.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Gather

open Function

/-! ### Sigma embeddings -/

section

variable {C D E : Type} (I : E → Type)

def atSig (a : E) : I a ↪ Sigma I := .sigmaMk a

def onSig (l : C ↪ E) : Sigma (fun c => I (l c)) ↪ Sigma I :=
  l.sigmaMap fun _ => .refl _

theorem split_sig {l : C ↪ E} {r : D ↪ E} (s : Split l r) : Split (onSig I l) (onSig I r) where
  disj _ _ h := s.disj _ _ (congrArg Sigma.fst h)
  cover := by
    rintro ⟨e, i⟩
    rcases s.cover e with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · exact .inl ⟨⟨c, i⟩, rfl⟩
    · exact .inr ⟨⟨d, i⟩, rfl⟩

def intoSig {A : Type} (g : ∀ a, A ↪ I a) : E × A ↪ Sigma I :=
  (Equiv.sigmaEquivProd E A).symm.toEmbedding.trans
    ((Embedding.refl E).sigmaMap fun a => g a)

theorem atSig_surj [Subsingleton E] (a : E) : Surjective (atSig I a) := by
  rintro ⟨b, j⟩
  obtain rfl : a = b := Subsingleton.elim ..
  exact ⟨j, rfl⟩

end

/-! ### Gathered pins and subfamily maps -/

variable {I : Type} [Finite I] {P : Pins I}
variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
variable (x : E → Ctx P)

abbrev Anc := Sigma (fun a => (x a).I)
abbrev Pin := Sigma (fun a => (x a).P.J)

open scoped Classical in
@[instance_reducible]
def pins : Pins (Anc x) where
  J := Pin x
  mat :=
    QMat.ofMatrix (Matrix.of (fun ⟨a, i⟩ ⟨b, j⟩ =>
      if h : a = b then (x a).P.mat i (h.symm ▸ j) else 0))

open scoped Classical in
theorem mat (a i b j)
    : (pins x).mat ⟨a, i⟩ ⟨b, j⟩ = if h : a = b then (x a).P.mat i (h.symm ▸ j) else 0 :=
  rfl

def place (a : E) : PinEmb (x a).P (pins x) where
  anc := atSig (fun a => (x a).I) a
  pin := atSig (fun a => (x a).P.J) a
  compat := by
    apply PinEmb.compat_iff.mpr
    constructor
    · intro i j
      exact (mat x a i a j).trans (dite_eq_left rfl)
    · rintro ⟨b, i⟩ h j
      have hba : b ≠ a := by rintro rfl; exact h ⟨i, rfl⟩
      exact (mat x b i a j).trans (dite_eq_right hba)
def part (l : C ↪ E) : PinEmb (pins (x ∘ l)) (pins x) where
  anc := onSig (fun a => (x a).I) l
  pin := onSig (fun a => (x a).P.J) l
  compat := by
    apply QMat.ext
    rintro i ⟨a, j⟩
    rw [show (⟨a, j⟩ : (pins (x ∘ l)).J) = (place (x ∘ l) a).pin j from rfl,
      ← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply]
    congr 1
    exact (place (x ∘ l) a).compat_cols (place x (l a)) rfl rfl

def display : PinEmb (P.repeat E) (pins x) where
  anc := intoSig _ (fun a => (x a).incl.anc)
  pin := intoSig _ (fun a => (x a).incl.pin)
  compat := by
    apply QMat.ext
    rintro i ⟨a, j⟩
    rw [show (⟨a, j⟩ : (P.repeat E).J) = (P.slot a).pin j from rfl, ← QMat.mul_adj_select_apply,
      ← QMat.mul_adj_select_apply]
    congr 1
    exact (P.slot a).compat_cols ((x a).incl.trans (place x a)) rfl rfl

/-! ### Colors -/

/-- Coloring data for the gathered context. -/
structure Palette where
  shade : Anc x ↪ ℕ
  paint : Pin x ↪ ℕ

def choose : Palette x := ⟨
  (freshColors (Set.finite_empty (α := ℕ)) (Anc x)).choose,
  (freshColors (Set.finite_empty (α := ℕ)) (Pin x)).choose
⟩

namespace Palette

variable {x} (p : Palette x)

/-- Induced coloring of subfamily. -/
def restrict (l : C ↪ E) : Palette (x ∘ l) :=
  ⟨(part x l).anc.trans p.shade, (part x l).pin.trans p.paint⟩

/-- Gathered context. -/
@[instance_reducible]
def gather : Ctx (P.repeat E) where
  I := Anc x
  P := pins x
  shade := p.shade
  paint := p.paint
  incl := display x

/-- Slot context with induced coloring. -/
@[instance_reducible]
def leaf (a : E) : Ctx P := {
  x a with
  shade := (place x a).anc.trans p.shade
  paint := (place x a).pin.trans p.paint
}

def colorIso (a : E) : Desk.Iso (x a).toDesk (p.leaf a).toDesk :=
  ⟨.refl _, surjective_id, surjective_id⟩

def leafEmb (a : E) : Desk.Emb (p.leaf a).toDesk p.gather.toDesk :=
  ⟨place x a, fun _ => rfl, fun _ => rfl⟩

def subEmb (l : C ↪ E) : Desk.Emb (p.restrict l).gather.toDesk p.gather.toDesk :=
  ⟨part x l, fun _ => rfl, fun _ => rfl⟩

/-- Any partition. -/
def split {l : C ↪ E} {r : D ↪ E} (s : Split l r)
    : Ctx.Sum (P.repeatEmb l) (P.repeatEmb r) (p.restrict l).gather (p.restrict r).gather
      p.gather where
  left := p.subEmb l
  right := p.subEmb r
  anc := split_sig (fun a => (x a).I) s
  pin := split_sig (fun a => (x a).P.J) s
  left_comm := rfl
  right_comm := rfl

/-- Change colors. -/
def iso (q : Palette x) : p.gather.Iso q.gather := ⟨⟨.refl _, surjective_id, surjective_id⟩, rfl⟩

theorem weighs_leaf (a : E) {X} (h : (x a).Weighs X) : (p.leaf a).Weighs X :=
  ⟨h.pos, h.free, h.covariance⟩

/-- Single slot: retag all the way to the gather. -/
def single [Subsingleton E] (a : E) : Desk.Iso (x a).toDesk p.gather.toDesk :=
  ⟨place x a, atSig_surj _ _, atSig_surj _ _⟩

/-! ### Context weight -/

theorem weighs_empty [IsEmpty E] (Z : HMat (E × I)) : p.gather.Weighs Z := by
  let : IsEmpty p.gather.I := ⟨fun a => isEmptyElim a.1⟩
  constructor
  · intro v hv
    exact (hv (QMat.ext fun a _ => isEmptyElim a)).elim
  · exact p.gather.incl.free_of_surjective fun a => isEmptyElim a.1
  · exact ⟨0, QMat.ext (fun a _ => isEmptyElim a), HMat.ext (QMat.ext (fun a _ => isEmptyElim a.1))⟩

/-- Split off a single slot. In the one-slot case its complement is empty. -/
theorem weighs (X : E → HMat I) (h : ∀ a, (x a).Weighs (X a))
    : p.gather.Weighs (HMat.blockDiag X) := by
  classical
  induction n : Fintype.card E using Nat.strong_induction_on generalizing E with
  | h _ ih =>
    cases isEmpty_or_nonempty E
    · exact p.weighs_empty _
    obtain ⟨a⟩ := ‹Nonempty E›
    let r := Embedding.subtype (· ≠ a)
    have rows (J : Type) : Split (Embedding.sectR a J) (r.prodMap (.refl J)) := by
      refine ⟨fun _ j e => j.1.2 (congrArg Prod.fst e).symm, ?_⟩
      rintro ⟨b, i⟩
      by_cases hb : b = a
      · subst b; exact .inl ⟨i, rfl⟩
      · exact .inr ⟨(⟨b, hb⟩, i), rfl⟩
    have cols (J : E → Type) : Split (atSig J a) (onSig J r) := by
      refine ⟨fun _ j e => j.1.2 (congrArg Sigma.fst e).symm, ?_⟩
      rintro ⟨b, i⟩
      by_cases hb : b = a
      · subst b; exact .inl ⟨i, rfl⟩
      · exact .inr ⟨⟨⟨b, hb⟩, i⟩, rfl⟩
    have s : PinSum (P.slot a) (P.repeatEmb r) := ⟨rows I, rows P.J⟩
    have t : Ctx.Sum (P.slot a) (P.repeatEmb r) (p.leaf a) (p.restrict r).gather p.gather :=
      ⟨⟨p.leafEmb a, p.subEmb r, cols (fun b => (x b).I), cols (fun b => (x b).P.J)⟩, rfl, rfl⟩
    have block : s.anc.block (X a) (HMat.blockDiag (X ∘ r)) = HMat.blockDiag X := by
      apply HMat.ext
      rw [Split.mat_block]
      apply s.anc.row_ext
      · rw [Split.left_qblock]
        exact (QMat.slot_mul_blockDiag a (fun i => (X i).mat)).symm
      · rw [Split.right_qblock]
        exact (Split.select_prod_mul_blockDiag r (fun i => (X i).mat)).symm
    rw [← block]
    refine t.weighs s (p.weighs_leaf a (h a)) ?_
    refine ih _ ?_ (p.restrict r) (X ∘ r) (fun b => h (r b)) rfl
    rw [← n]
    exact Fintype.card_subtype_lt (x := a) (not_not.mpr rfl)

end Palette
end Gather
end OAI.NumberTheory.BSD.RADCOM.C10
