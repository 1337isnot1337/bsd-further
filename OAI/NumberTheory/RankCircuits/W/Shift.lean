/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.WCompiler
public import OAI.NumberTheory.RankCircuits.WTag

/-!
# Accepted tests, shell labels and shifts of worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped NumberField

variable {S : Scene} {p : Nat.Primes} {α β : Type}

/-- Explicit form of one compiled test's target. -/
def WLabel.Accepts
    (l : WLabel S) (N : Word S (Cp p) α → ℝ) (f : α → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ)
    : Prop :=
  let t := l.test f j 0 h d n
  Meets N t.word t.F t.U (fun r => t.h + t.d * r)

/-- Label for a single p-shell. -/
def WLabel.shell (p : Nat.Primes) (F : Frame S) (a : ℝ) (ha : 0 < a) (k : ℕ) : WLabel S where
  F := F
  U := strip a (p.val * a)
  cell :=
    F.slab_cell ⟨
      a,
      _,
      ha,
      by
        simpa using
          mul_lt_mul_of_pos_right (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt) ha
    ⟩
  pos := ⟨a, p.val * a, ha, Subset.rfl⟩
  k := k

namespace World

/-- transport to center+e, possibly also extending -/
def Shift (w w' : World S p α) (e : ℝ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M) (h : IsCell U),
    HBd U
      → ∀ b,
        (∀ q ∈ U, e * q.fst ≤ b)
          → ∀ v : Word S (Cp p) α, w'.N (v.cut F U h) ≤ Real.exp b * w.N (v.cut F U h)

lemma proj_eq_zero_iff (w : World S p α) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (f : α → Ainf p) :
    w.proj F U f = 0 ↔ ∀ j : ℤ,
      w.N ((Word.leaf (fun a => W.ghost j (f a))).cut F _
        (h.smul (Model.scale_pos p j))) = 0 := by
  simp only [N,Model.Symbol.eval,norm_eq_zero]
  have g (j) : W.ghost j (w.proj F U f) = _ := Eq.trans
    (w.M.ghost_e F h _ j) (congrArg _ (w.x.ghost_wval f j))
  simp only [← g]
  constructor
  · intro e j; rw [e,map_zero]
  · intro e; exact W.ext fun j => by rw [e,map_zero]

end World

end OAI.NumberTheory.RankCircuits.Spectrum
