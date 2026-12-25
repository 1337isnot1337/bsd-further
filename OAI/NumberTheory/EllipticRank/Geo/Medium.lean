/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Geo.Frames

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Tape rewrite interface (projected values coded as bounded naturals). -/
structure Medium (p : Stage) where
  Tape : Type
  [fin : Fintype Tape]
  read : Block → Tape → ℕ
  write : Block → ℕ → Tape → Tape
  card : Fintype.card Tape = p.blank.lanes
  bound (a x) : read a x < a.rank p
  recover {a k} (h : k < Block.rank a p) (x) : read a (write a k x) = k
  rewrite (a x) : write a (read a x) x = x
  overwrite (a k l x) : write a k (write a l x) = write a k x
  apart {a b} (h : Block.Compat a b) (l x) : read a (write b l x) = read a x
  swap {a b} (h : Block.Compat a b) (k l x) : write a k (write b l x) = write b l (write a k x)

attribute [instance] Medium.fin

namespace Frames

variable {p : Stage} (a : Block)

def read (x : Space p) : Digit p a :=
  (x.1 a.hue, fun i => (tapeLight a).rangeRestrict (x.2 i))

/-- Replace the private row. On shared rows add only the change in the
projected component, leaving the complementary component intact. -/
def write (d : Digit p a) (x : Space p) : Space p :=
  (Function.update x.1 a.hue d.1, fun i => x.2 i + ((d.2 i).val - ((read a x).2 i).val))

theorem read_write (d : Digit p a) (x : Space p) : read a (write a d x) = d := by
  refine Prod.ext (Function.update_self ..) ?_
  funext i
  apply Subtype.ext
  obtain ⟨y, hy⟩ := (d.2 i).property
  change tapeLight a (x.2 i + ((d.2 i).val - tapeLight a (x.2 i))) = (d.2 i).val
  rw [← hy, map_add, map_sub, tape_idem, tape_idem]
  abel

theorem write_read (x : Space p) : write a (read a x) x = x := by
  simp [write, read]

theorem overwrite (d e : Digit p a) (x : Space p) :
    write a d (write a e x) = write a d x := by
  refine Prod.ext (Function.update_idem ..) ?_
  funext i
  rw [write, read_write]
  simp only [write]
  abel

variable {a b : Block}

theorem read_apart (h : a.Compat b) (e : Digit p b) (x : Space p) :
    read a (write b e x) = read a x := by
  refine Prod.ext (Function.update_of_ne (FW.Compat.ne h) _ _) ?_
  funext i
  apply Subtype.ext
  obtain ⟨y, hy⟩ := (e.2 i).property
  change tapeLight a (x.2 i + ((e.2 i).val - tapeLight b (x.2 i))) = tapeLight a (x.2 i)
  rw [← hy, map_add, map_sub, tape_apart h, tape_apart h, sub_zero, add_zero]

theorem write_comm (h : a.Compat b) (d : Digit p a) (e : Digit p b) (x : Space p) :
    write a d (write b e x) = write b e (write a d x) := by
  refine Prod.ext (Function.update_comm (FW.Compat.ne h.symm) _ _ _) ?_
  funext i
  rw [write, read_apart h]
  conv_rhs => rw [write, read_apart h.symm]
  simp only [write]
  exact add_right_comm _ _ _

end Frames

/-- Encode each block's private row and shared projections as one bounded natural. -/
theorem hasMedium (p : Stage) : Nonempty (Medium p) := by
  classical
  have eq (a) : Fintype.card (Frames.Digit p a) = a.rank p :=
    Nat.card_eq_fintype_card.symm.trans (Frames.card_digit p a)
  let code (a) := Fintype.equivFinOfCardEq (eq a)
  let parse (a : Block) (k : ℕ) := (code a).symm ⟨k % a.rank p, Nat.mod_lt _ (p.width_pos _)⟩
  refine ⟨{
    Tape := Frames.Space p
    read := fun a x => (code a (Frames.read a x)).val
    write := fun a k x => Frames.write a (parse a k) x
    card := Frames.space_card p
    bound := fun _ _ => Fin.isLt _
    recover := ?_
    rewrite := ?_
    overwrite := fun a _ _ _ => Frames.overwrite a ..
    apart := ?_
    swap := fun h _ _ _ => Frames.write_comm h ..
  }⟩
  · intro a k h x
    rw [Frames.read_write]
    unfold parse
    rw [Equiv.apply_symm_apply]
    exact Nat.mod_eq_of_lt h
  · intro a x
    have inv (f) : parse a (code a f).val = f := by
      apply (code a).injective
      unfold parse
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (Nat.mod_eq_of_lt (code a f).isLt)
    rw [inv, Frames.write_read]
  · intro a b h l x
    rw [Frames.read_apart h]

def medium (p) := (hasMedium p).some

abbrev Celluloid (p : Stage) := (medium p).Tape

namespace Block
variable {p : Stage}

def read (a : Block) (x : Celluloid p) := (medium p).read a x

def put (a : Block) (k : ℕ) (x : Celluloid p) := (medium p).write a k x

def wipe (a : Block) (x : Celluloid p) := a.put 0 x

variable (a : Block)

theorem bound (x : Celluloid p) : a.read x < a.rank p := (medium p).bound ..

@[simp]
theorem put_read (x : Celluloid p) : a.put (a.read x) x = x := (medium p).rewrite ..

@[simp]
theorem put_put (k l) (x : Celluloid p) : a.put k (a.put l x) = a.put k x := (medium p).overwrite ..

@[simp]
theorem read_put {k} (h : k < a.rank p) (x : Celluloid p) : a.read (a.put k x) = k :=
  (medium p).recover h x

@[simp]
theorem put_wipe (k) (x : Celluloid p) : a.put k (a.wipe x) = a.put k x := a.put_put ..

@[simp]
theorem wipe_put (k) (x : Celluloid p) : a.wipe (a.put k x) = a.wipe x := a.put_put ..

variable {a b : Block} {x y : Celluloid p}

theorem wipe_eq_iff : a.wipe x = a.wipe y ↔ a.put (a.read y) x = y := ⟨
  fun e => by rw [← a.put_wipe _ x, e, put_wipe, put_read],
  fun e => (a.wipe_put _ _).symm.trans (congrArg a.wipe e)
⟩

theorem Compat.apart (h : a.Compat b) (l) (x : Celluloid p) : a.read (b.put l x) = a.read x :=
  (medium p).apart h ..

theorem Compat.swap (h : a.Compat b) (k l) (x : Celluloid p)
    : a.put k (b.put l x) = b.put l (a.put k x) :=
  (medium p).swap h ..

theorem Compat.read (h : a.Compat b) (e : b.wipe x = b.wipe y) : a.read x = a.read y :=
  (h.apart (b.read y) x).symm.trans (congrArg a.read (wipe_eq_iff.mp e))

end Block
end OAI.NumberTheory.EllipticRank.Geo
