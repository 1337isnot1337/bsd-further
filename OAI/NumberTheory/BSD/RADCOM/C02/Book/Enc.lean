/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Flags
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open BookData

/-- Finite with power-of-two cardinal. -/
def Binary (α : Type*) : Prop := ∃ n : ℕ, Nat.card α = 2 ^ n

namespace Binary

variable {α β : Type*}

lemma card_pos (h : Binary α) : 0 < Nat.card α := by
  obtain ⟨n, e⟩ := h
  rw [e]; exact pow_pos (by decide) _

lemma finite (h : Binary α) : Finite α := (Nat.card_pos_iff.mp h.card_pos).2

lemma nonempty (h : Binary α) : Nonempty α := (Nat.card_pos_iff.mp h.card_pos).1

lemma equiv (h : Binary α) (e : α ≃ β) : Binary β :=
  h.imp fun _ hn => (Nat.card_congr e.symm).trans hn

lemma wire (n : ℕ) : Binary (Wire n) := ⟨n, Wire.card _⟩

lemma prod (h : Binary α) (k : Binary β) : Binary (α × β) := by
  obtain ⟨m,em⟩ := h; obtain ⟨n,en⟩ := k
  exact ⟨m+n, by rw [Nat.card_prod, pow_add, em, en]⟩

lemma pi {β : α → Type*} [Finite α] (h : ∀ i, Binary (β i)) : Binary (∀ i, β i) := by
  cases nonempty_fintype α
  choose n e using h
  exact ⟨∑ i, n i, by rw [Nat.card_pi]; simp_rw [e, Finset.prod_pow_eq_pow_sum]⟩

lemma arrow (h : Binary β) (α : Type*) [Finite α] : Binary (α → β) := pi fun _ => h

lemma labeling (h : Binary α) : ∃ n : ℕ, Nonempty (α ≃ Wire n) := by
  have := h.finite
  obtain ⟨n,e⟩ := h
  exact ⟨n, Finite.card_eq.mp (e.trans (Wire.card n).symm)⟩

end Binary

namespace Coh.Book
open Sheet OAI.NumberTheory.HeckeWeil Information ProbabilityTheory
open scoped Real
variable {W : Coh} [W.Metric] (B : W.Book)

/-- Encoding a finite label alphabet as a binary register. -/
structure Enc (α : Type) where
  n : ℕ
  label : α ≃ Wire n
  box : W.C.Ob
  link : W.C.Arr
  on : link :ₒ box ⟶ B.bit ^ n
  iso : link.Iso

variable {α β : Type}

def decode {n} (label : α ≃ Wire n) : B.Enc α where
  n := n
  label := label
  box := B.bit ^ n
  link := (B.bit ^ n).id
  on := by wt
  iso := by wt

def encode (h : Binary α) : B.Enc α :=
  B.decode h.labeling.choose_spec.some

def unit : B.Enc Unit where
  n := 0
  label := Equiv.ofUnique _ _
  box := 1
  link := (1 : W.C.Ob).id
  on := by rw [pow_zero]; wt
  iso := by wt

@[simp] lemma box_unit : B.unit.box = 1 := rfl

namespace Enc
variable {B} (e : B.Enc α)

section
include e
lemma binary : Binary α := (Binary.wire e.n).equiv e.label.symm
lemma finite : Finite α := e.binary.finite
lemma nonempty : Nonempty α := e.binary.nonempty
end

def prod (f : B.Enc β) : B.Enc (α × β) where
  n := e.n + f.n
  label := (e.label.prodCongr f.label).trans (Wire.zip rfl)
  box := e.box * f.box
  link := e.link * f.link
  on := by rw [pow_add]; exact e.on.mul f.on
  iso := by exact e.iso.mul f.iso

@[simp] lemma box_prod (f : B.Enc β) : (e.prod f).box = e.box * f.box := rfl

/-! ### Actions and readings -/

/-- Extend the book action to heterogeneous wire lengths (necessarily equal). -/
def perm (B : W.Book) {n m} (g : Wire n ≃ Wire m) : W.C.Arr :=
  B.perm (g.trans (Equiv.cast (congrArg Wire (Wire.eq g).symm)))

opaque arrowAux (f : B.Enc β) (g : α ≃ β) :
    {a // a = (f.link.inv ⊚ perm B (e.label.symm.trans (g.trans f.label)) ⊚ e.link).back} :=
  ⟨_, rfl⟩

/-- Action on boxes (**contravariant**). -/
def arrow (f : B.Enc β) (g : α ≃ β) : W.C.Back.Arr :=
  (e.arrowAux f g).val

/-- Dualizing a flag by taking annihilators and negating scores. -/
def flip {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
    (x : X.Flag) : C.Back.NFlag :=
  X.back.flag fun t => X.perp
    (⨆ s > -t, (AR.cut x s : Set.Iic X.full) : Set.Iic X.full).val

opaque readAux (r : α → β) :
    {x // x = (W.Harr e.link.back).act (flip ((B.page e.n).read (r ∘ e.label.symm)))} :=
  ⟨_, rfl⟩

/-- Score flag of a balanced reading. -/
def read (r : α → β) : W.G.Back.NFlag :=
  (e.readAux r).val

/-- The remaining laws use strictness or tensor compatibility of the ambient world.
The arrow identities and metric properties of readings hold for every book. -/
class Laws (B : W.Book) : Prop where
  register {α : Type} (e : B.Enc α) : W.Register e.box
  read_fst {α β γ : Type} (e : B.Enc α) (f : B.Enc β) {r : α → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.1) = (e.read r).rr (W.H f.box)
  read_snd {α β γ : Type} (e : B.Enc α) (f : B.Enc β) {r : β → γ} (hr : Uniform r) :
    (e.prod f).read (fun z => r z.2) = (f.read r).ll (W.H e.box)
  read_prod {α β α' β' : Type} (e : B.Enc α) (f : B.Enc β)
      {r : α → α'} {s : β → β'} (hr : Uniform r) (hs : Uniform s) :
    (e.prod f).read (fun z => (r z.1, s z.2)) = e.read r * f.read s
  freeF_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    W.FreeF e.box (e.read r)
  compl_read {α β : Type} (e : B.Enc α) {r : α → β} (hr : Uniform r) :
    ∃ Y : ℝ → W.G.Back.Cut, Monotone Y ∧ ∀ t, W.Free e.box (Y t) ∧
      Disjoint ((e.read r).cut t) (Y t) ∧
      (e.read r).cut t ⊔ Y t = (W.H e.box).full

export Laws (register read_fst read_snd read_prod freeF_read compl_read)

end Enc

class EncAPI : Prop where
  laws {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] (B : W.Book) : Enc.Laws B

attribute [instance] EncAPI.laws

end Coh.Book
end OAI.NumberTheory.BSD.RADCOM
