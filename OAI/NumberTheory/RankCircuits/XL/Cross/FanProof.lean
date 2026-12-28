/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Fan
import OAI.NumberTheory.RankCircuits.XL.Cross.Chart
import OAI.NumberTheory.RankCircuits.XL.Cross.Expand
import OAI.NumberTheory.RankCircuits.XL.Cross.Detection

public section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open Nat (Primes)

/-- Reconstruction probes with quadrant and approximation properties. -/
theorem detect {p : Primes} (hp : 3 ≤ p.val) (M : ℕ) {B : ℕ} (hB : p.val ≤ B) :
    ∃ N : ℕ,
      N ≠ 0 ∧ ∀ {t}, Diagnostic p t → ∀ s : SymH p t, s ≠ 0 → ∃ P : Page p t M B N, P.b 1 s ≠ 0 := by
  obtain ⟨L, w⟩ := exists_mesh hp M hB
  refine ⟨2 * L, mul_ne_zero (by decide) w.ne, ?_⟩
  intro t d s hs
  obtain ⟨k, h⟩ := jumps_detect two hp d hs
  have aim := aimed_of_jumpN h
  exact ⟨
    {
      b := probe B k
      zero := probe_zero B k
      sparse := fun _ => probe_sparse
      hecke := fun _ hq => probe_hecke hq
      weight := weight B k
      expand := fun _ fix => probe_expand hp w.bound aim fix
      vanish := fun _ => w.vanish aim
      periodic := fun _ fix _ _ e => w.periodic k fix e
      approx := fun short => w.approx aim short
    },
    probe_one_ne h
  ⟩

end OAI.NumberTheory.RankCircuits.XL.Cross
