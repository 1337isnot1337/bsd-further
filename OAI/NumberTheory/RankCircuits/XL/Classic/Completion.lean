/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.XL.North.Prime
public import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.RankCircuits.XL.Classic.Cadence

/-! Continuation from strongly modular Euler data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Cadence
open UpperHalfPlane
open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

theorem Atlas.Strong.continuation {A : Atlas} (ha : A.Strong) (E : WeierstrassCurve ℚ)
    (h : ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) =
      A.poly q) :
    ∃ L, HW.IsLFunction E L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries A.tune s := by
  obtain ⟨N, hn⟩ := ha
  let : NeZero N := ⟨hn.pos.ne'⟩
  obtain ⟨f, hs, he⟩ := hn.cusp
  change Score f A.tune at hs
  have hd : Differentiable ℂ (completed f) := by
    rcases he with he | he
    · exact (fe (w := -1) (by simp) (by simpa using he)).1
    · exact (fe (w := 1) (by simp) (by simpa using he)).1
  refine ⟨plain f, ⟨plain_diff hd, ?_⟩, fun _ hσ => plain_eq hs hσ⟩
  intro s hσ
  rw [plain_eq hs hσ]
  unfold HW.localFactor
  simp_rw [h]
  exact A.euler hσ

end OAI.NumberTheory.RankCircuits.XL.Classic
