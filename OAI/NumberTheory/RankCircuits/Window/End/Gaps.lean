/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Cell.Average
import Mathlib.Data.Nat.PrimeFin

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

private lemma near_pi {p : Nat.Primes} {x δ : ℝ} (ht : TraceAngle p x) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ |cos (2*k*x) - -1| < δ := by
  by_cases h : x = π/2
  · exact ⟨1,zero_lt_one,by simpa [h,mul_div_cancel₀] using hd⟩
  -- Shift the dense orbit by one step to get a positive index.
  let F (φ : Angle) := |((φ + x) + (φ + x)).cos - -1|
  have cont : Continuous F := by
    have := Angle.continuous_cos
    unfold F
    fun_prop
  have small : F (↑(π / 2 : ℝ) - (x : Angle)) < δ := by
    unfold F
    rw [sub_add_cancel, ← Angle.coe_add, add_halves, Angle.cos_coe, cos_pi, sub_self, abs_zero]
    exact hd
  obtain ⟨n, hn⟩ := (denseAngle (ht.irrational h)).exists_mem_open
    (isOpen_lt cont (continuous_const (y := δ))) ⟨_, small⟩
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  change F (n • (x : Angle)) < δ at hn
  unfold F at hn
  rw [← succ_nsmul, ← Angle.natCast_mul_eq_nsmul, ← Angle.coe_add, Angle.cos_coe,
    ← two_mul, ← mul_assoc] at hn
  exact hn

lemma CellBound.gap {X U D c : ℝ} {G : ℝ → Prop}
    (h : CellBound S θ X U D c) (hS : Sᶜ.Finite)
    (ht : ∀ p ∈ S, TraceAngle p (θ p)) (hg : ∀ᶠ g in atTop, G g) :
    ∃ g, G g ∧ LayoutBound S θ X U D c g := by
  obtain ⟨T,δ,hδ,ha⟩ := h
  obtain ⟨V,hV⟩ := eventually_atTop.mp hg
  have high : ∀ᶠ p : Nat.Primes in cofinite, max V T < logp p :=
    (finite_logp_le (max V T)).subset fun p h => show logp p ≤ max V T from not_lt.mp h
  obtain ⟨p,hp,hpl⟩ := ((show ∀ᶠ p in cofinite, p ∈ S from hS).and high).exists
  rw [max_lt_iff] at hpl
  obtain ⟨k,hk,hc⟩ := near_pi (ht p hp) hδ
  refine ⟨_, ?_, ha p hp hpl.2 k hk hc⟩
  apply hV
  exact hpl.1.le.trans (le_mul_of_one_le_left (logp_pos p).le
    (by have : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith))

lemma jitter_le (X : ℝ) : jitter X ≤ exp (-(100*X)) := by
  rw [jitter, exp_neg]
  gcongr
  exact ((Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

lemma jitWeight_le {X : ℝ} (hx : 0 ≤ X) : jitWeight X ≤ exp (-X) := calc
  _ ≤ jitter X ^ 2 := div_le_self (by positivity) (by norm_num)
  _ ≤ exp (-(100*X)) ^ 2 := pow_le_pow_left₀ (jitter_pos _).le (jitter_le _) _
  _ ≤ _ := by rw [sq, ← exp_add]; gcongr; linarith

end OAI.NumberTheory.RankCircuits.Window
