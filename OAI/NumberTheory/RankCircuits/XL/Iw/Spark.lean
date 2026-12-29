/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b c : Multiset (Option ι)} {z v : H}

/-- Degree-d multisets. -/
lemma palette_finite [Finite ι] (d : ℕ) : {s : Multiset ι | s.card = d}.Finite := by
  classical
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective (β := ι → Fin (d+1)) (fun s i => ⟨s.1.count i, ?_⟩) ?_
  · exact Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans s.2.le)
  · intro s t e
    exact Subtype.ext (Multiset.ext' (fun i => congrArg Fin.val (congrFun e i)))

/--
A spark for a means: cool to degree |a| + 1 and only
the symbol at a can be nonzero in degree |a|.
-/
structure Spark (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) (x : H) : Prop where
  cool : Cool D (a.card + 1) x
  other : ∀ ⦃b : Multiset (Option ι)⦄, b.card = a.card → b ≠ a → ink D b x = 0

lemma Spark.lower (hx : Spark D (a+b) x) (gr : Grade D) :
    Spark D a (ink D b x) := by
  constructor
  · exact (hx.cool.tint b).mono (by rw [Multiset.card_add]; omega)
  · intro c hc hne
    rw [gr.fuse hx.cool c b (by rw [Multiset.card_add, hc])]
    exact hx.other (by simp [hc]) (by simpa using hne)

/-- Full leading jets in degrees < n. -/
def Fire (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ a : Multiset (Option ι), a.card < n → ∀ x ∈ M, Cool D 1 x → ∃ y ∈ M, Spark D a y ∧ ink D a y = x

end OAI.NumberTheory.RankCircuits.XL.Iw
