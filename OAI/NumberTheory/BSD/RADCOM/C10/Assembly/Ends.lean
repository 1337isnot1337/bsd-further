/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Pairs of endpoints and their box product
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

@[ext]
structure Ends (L : Type*) where
  lo : L
  hi : L

namespace Ends

variable {L M N : Type*}

def map (e : Ends L) (f : L → M) : Ends M := ⟨f e.lo, f e.hi⟩

@[simp]
theorem map_lo (e : Ends L) (f : L → M) : (e.map f).lo = f e.lo := rfl
@[simp]
theorem map_hi (e : Ends L) (f : L → M) : (e.map f).hi = f e.hi := rfl

structure Valid [LE L] (e : Ends L) (a : L) : Prop where
  le : e.lo ≤ e.hi
  hi : e.hi ≤ a

/-- Narrow pair, given product. -/
def box [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) : Ends N :=
  ⟨g e.lo f.hi ⊔ g e.hi f.lo, g e.hi f.hi⟩

instance [Max L] [Mul L] : Mul (Ends L) := ⟨fun e f => e.box f (· * ·)⟩

@[simp]
theorem box_lo [Max N] (e : Ends L) (f : Ends M) (g : L → M → N)
    : (e.box f g).lo = g e.lo f.hi ⊔ g e.hi f.lo :=
  rfl
@[simp]
theorem box_hi [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) : (e.box f g).hi = g e.hi f.hi :=
  rfl
@[simp]
theorem mul_lo [Max L] [Mul L] (e f : Ends L) : (e * f).lo = e.lo * f.hi ⊔ e.hi * f.lo := rfl
@[simp]
theorem mul_hi [Max L] [Mul L] (e f : Ends L) : (e * f).hi = e.hi * f.hi := rfl

end Ends
end OAI.NumberTheory.BSD.RADCOM.C10
