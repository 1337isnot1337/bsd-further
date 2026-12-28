/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Rows

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
universe u

namespace Rows
variable {p : Nat.Primes} {D : Type} [AddCommGroup D]

def dir (l k : Rows p D) (t : ℝ) : ℝ := Rows.len (l ++ k.shift t) - Rows.len (k.shift t)

/-- Depth matching. -/
def Covers (l k : Rows p D) : Prop := ∀ r ∈ k, r.2 ≤ 0 ∨ ∃ b : ℝ, (r.1, b) ∈ l ∧ r.2 ≤ b

/-- Product on independent variables. -/
def prod {E : Type} [AddCommGroup E] (l : Rows p D) (k : Rows p E) : Rows p (D × E) :=
  l.comp (AddMonoidHom.fst D E) ++ k.comp (AddMonoidHom.snd D E)

lemma ker_nil : Rows.ker ([] : Rows p D) = ⊤ := by
  ext
  simp [mem_ker]

lemma ker_append (l k : Rows p D) :
    Rows.ker (l ++ k) = l.ker ⊓ k.ker := by
  ext
  simp only [Submodule.mem_inf, mem_ker, List.mem_append, or_imp, forall_and]

lemma ker_cons (r : Row p D) (a : ℝ) (l : Rows p D) :
    Rows.ker ((r,a) :: l) = r.ker a ⊓ l.ker := by
  ext
  simp [mem_ker]

end Rows

/-- Row forcing over a general Witt algebra. -/
class TransferAPI : Prop where
  one_digit
    {p : Nat.Primes} {D : Type} [AddCommGroup D]
    {B : Type u} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    {ι : Type} [Fintype ι]
    (l : Rows p D) (x : ι → D) (y : ι → W p B)
    (h : ∀ z ∈ l, W.Deep z.1.k z.2 (∑ i, y i * W.scalar B (z.1.val (x i))))
    (r : Row p D) (a : ℝ)
    : W.Deep r.k (a - Rows.len ((r, a) :: l) + l.len) (∑ i, y i * W.scalar B (r.val (x i)))

end OAI.NumberTheory.BSD.RADCOM.Witt
