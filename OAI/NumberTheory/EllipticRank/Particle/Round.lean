/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Scatter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

namespace Game

variable (g : Game)

/-- A tape needs at most `R ^ 2 * k * H` slots. There are at most `R ^ 4` tapes.
Counting the keys separately for each task costs a further factor of `R`.
The remaining two factors cover the arrivals throughout the flow. -/
theorem widths (k H : ℕ) (hk : 1 ≤ k) (hH : 1 ≤ H)
    : let d := g.R * (g.n * k)
      g.docketWidth d H ≤ k * (H * g.R ^ 9) ∧
        1 + g.R * (g.rowWidth d H * g.R) ≤ k * (H * g.R ^ 9) := by
  intro d
  have two := g.ok.two
  have np : 1 ≤ g.n := Fintype.card_pos
  have nr : 16 * g.n ≤ g.R := g.ok.tasks
  have tasks : g.n + 2 ≤ g.R := by omega
  have tape : g.tapeWidth d H ≤ g.R ^ 2 * (k * H) := by
    have extra : g.n + 1 ≤ g.R * k :=
      le_trans (by omega) (Nat.le_mul_of_pos_right g.R hk)
    -- One extra group of R * k slots covers the tangents and normalization.
    unfold tapeWidth
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold d
    nlinarith [Nat.mul_le_mul_right (g.R * k) tasks]
  -- Reserve one panel for the old dockets, one for the tests and one per task.
  let slots := g.n * g.R ^ 3 * g.tapeWidth d H
  have tests : d + 1 ≤ slots := by
    have inTape : d + 1 ≤ g.tapeWidth d H :=
      le_trans (by omega) (Nat.le_mul_of_pos_right (d + g.n + 1) hH)
    exact inTape.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have panel : slots + g.rowWidth d H ≤ (g.n + 2) * slots := by
    change slots + (d + g.n * slots + 1) ≤ _
    rw [add_mul, two_mul]
    omega
  have bound : g.R ^ 2 * (slots + g.rowWidth d H) ≤ k * (H * g.R ^ 9) := by
    calc
      _ ≤ g.R ^ 2 * ((g.n + 2) * slots) := Nat.mul_le_mul_left _ panel
      _ ≤ g.R ^ 2 * (g.R * (g.R * g.R ^ 3 * (g.R ^ 2 * (k * H)))) := by
        unfold slots
        gcongr
        exact g.ok.many
      _ = _ := by ring
  rw [mul_add] at bound
  have room : slots ≤ g.R ^ 2 * slots := Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · refine (Nat.add_le_add room (Nat.mul_le_mul_right _ ?_)).trans bound
    exact Nat.le_self_pow (by decide) _
  · rw [mul_comm (g.rowWidth d H) g.R, ← mul_assoc, ← pow_two]
    exact (Nat.add_le_add (by omega) le_rfl).trans bound

private theorem reduce {z c : ℝ} (h : (1 + g.e) * c ≤ g.R * (z + 1 / 2) + g.n * g.M)
    : c + g.n * g.M ≤ g.R * (z / (1 + g.e) + 1 / 2) := by
  have p : 0 < 1 + g.e := by linarith [g.ok.pos]
  have hM := g.Mpos
  apply le_of_mul_le_mul_left _ p
  have e : (1 + g.e) * (g.R * (z / (1 + g.e) + 1 / 2)) = g.R * (z + 1 / 2) + (g.e * g.R) / 2 := by
    field_simp; ring
  rw [e]
  have h' : 16 * g.n * g.M ≤ g.e * g.R := g.ok.detail
  linarith [mul_le_mul_of_nonneg_right g.ok.small
    (show 0 ≤ (g.n:ℝ)*g.M by positivity),show 0 ≤ (g.n:ℝ)*g.M by positivity]

theorem step {H z} (hH : 1 ≤ H) (can : g.Can (z + 1 / 2) H)
    : g.Can (z / (1 + g.e) + 1 / 2) (H * g.R ^ 9) := by
  intro K _ f
  let L := Fin g.R × (g.I × Option K)
  let f' t i (k : Option K) := k.elim (fun _ => 1) (fun j => f j t i)
  choose F hF using fun x : L => g.due x.1 x.2.1 (f' x.1 x.2.1 x.2.2)
  obtain ⟨D, s, e, d, hd, h⟩ := g.present can (fun t x => F x t)

  have eq t (ht : t < g.R) i k : (g.float D t i).eval (f' t i k) = (g.x t i).eval (f' t i k) :=
    hF (⟨t, ht⟩, i, k) D (fun r hr => e r (hr.trans ht) _)
  let y : g.Tape := fun t i =>
    if ht : t < g.R then
      ⟨g.float D t i, (eq t ht i none).trans ((g.x t i).eval_const 1)⟩
    else
      g.x t i
  have rel t (ht : t < g.R) i : (y t i).toFMeasure = g.float D t i := by simp [y, ht]

  -- The extra test (`none`) preserves the total mass of each measure.
  obtain ⟨wd, ws⟩ := g.widths (Fintype.card K + 1) H (by omega) hH
  have size : Fintype.card L = g.R * (g.n * (Fintype.card K + 1)) := by simp [L, n]
  rw [size] at s hd
  refine
    ⟨y, ⟨?_, d, hd.trans wd, fun w hw hh => (g.bill_float rel hw).trans (g.reduce (h w hw hh))⟩, ?_⟩
  · intro t ht i
    rw [rel t ht]
    refine (g.card_float D _ s t ht.le i).trans (le_trans ?_ ws)
    gcongr
  · intro t ht i k
    rw [rel t ht]
    exact eq t ht i (some k)

theorem many_rounds (T : ℕ) : g.Can (g.M / (1 + g.e) ^ T + 1 / 2) (g.R ^ (1 + 9 * T)) := by
  induction T with
  | zero =>
    rw [pow_zero, div_one, Nat.mul_zero, Nat.add_zero, pow_one]
    exact g.can_zero
  | succ T ih =>
    rw [pow_succ (1 + _), ← div_div]
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact g.step (Nat.one_le_pow _ _ (by have := g.ok.two; omega)) ih

/-- Sparse obstruction in the pure challenge game. -/
theorem obstruct_small (T : ℕ) (h : 2 * g.M < (1 + g.e) ^ T)
    : ∃ docket : Finset g.Row,
      docket.card ≤ g.R ^ (2 + 9 * T) ∧ ∀ w, g.Box w → (∀ a ∈ docket, g.Claim w a) → False := by
  have lt : g.M / (1 + g.e) ^ T + 1 / 2 < 1 := by
    rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith [g.Mpos])]
    linarith
  obtain ⟨d, size, h⟩ := g.finish (g.many_rounds T) lt
  rw [show 2 + 9 * T = (1 + 9 * T) + 1 by omega, pow_succ']
  exact ⟨d, size.trans (Nat.mul_le_mul_right _ g.ok.two), h⟩
