/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Sharp
public import OAI.NumberTheory.RankCircuits.LT.CFT.Flag
public import OAI.NumberTheory.RankCircuits.LT.CFT.Tri
public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Box

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]

/-- Hasse norm theorem. -/
theorem hasse (t : Flight K L) (x : K) (h : ∀ r, ∃ y, t.NB r y = B.diag r x) :
    ∃ y, t.N y = x := by
  obtain ⟨_, c, _, _, _, s⟩ := ready (Pennon.flag t)
  exact raw_bridge t (fun x ⟨y, e⟩ => s.hasse c x y e) x h

/-- A nontrivial character killed by principal ideles and norms. -/
theorem norm_character (t : Flight K L) :
    ∃ χ : (Ade K)ˣ →* ℂ,
      Continuous χ ∧ (∀ a, χ (Ade.diagU a) = 1) ∧ (∀ y, χ (t.NAU y) = 1) ∧ (∀ x, χ x ^ t.d = 1)
        ∧ ∃ x, χ x ≠ 1 := by
  obtain ⟨_, _, _, _, _, h⟩ := ready (Pennon.flag t)
  exact h.character
