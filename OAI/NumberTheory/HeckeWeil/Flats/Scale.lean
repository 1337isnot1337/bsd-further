/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Oom

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.Flats

scoped notation "⌜" n "⌝" => shield n

local notation "gap" => ⌜1000000000000000000⌝

structure Scale where
  k : ℕ
  M : ℕ
  R0 : ℕ
  R : ℕ
  dS : ℕ
  k_upper : k ≤ M
  k_lower : k ≥ 1
  M_lower : M ≥ gap
  R0_lower : R0 ≥ gap * M
  R_lower : R ≥ gap * R0
  dS_lower : dS ≥ gap * R

namespace Scale

attribute [oom_hint] k_upper k_lower M_lower R0_lower R_lower dS_lower

variable (c : Scale)

-- The remaining parameters are determined by these five choices. Let oom
-- unfold each one when it reaches that parameter in a bound.
@[oom_hint] def S : ℕ := 2 ^ c.dS
@[oom_hint] def dp : ℕ := c.M * c.S
@[oom_hint] def dJ : ℕ := c.S ^ 2
@[oom_hint] def dH : ℕ := 10 * c.dJ
@[oom_hint] def dT : ℕ := c.S ^ 4
@[oom_hint] def r0 : ℕ := 2 ^ c.R0
@[oom_hint] def r : ℕ := 2 ^ c.R
@[oom_hint] def s : ℕ := 2 ^ c.S
@[oom_hint] def p : ℕ := 2 ^ c.dp
@[oom_hint] def J : ℕ := 2 ^ c.dJ
@[oom_hint] def H : ℕ := 2 ^ c.dH
@[oom_hint] def T : ℕ := 2 ^ c.dT
@[oom_hint] def h : ℕ := c.p ^ ⌜10000⌝
@[oom_hint] def P : ℕ := 2 ^ c.h * c.h / c.s ^ 4
@[oom_hint] def E : ℕ := c.T * c.P
@[oom_hint] def q : ℕ := c.H / c.p ^ 20

theorem dp_eq : c.dp = c.M * c.S := rfl
theorem r0_eq : c.r0 = 2 ^ c.R0 := rfl
theorem r_eq : c.r = 2 ^ c.R := rfl
theorem s_eq : c.s = 2 ^ c.S := rfl
theorem H_eq : c.H = 2 ^ c.dH := rfl
theorem T_eq : c.T = 2 ^ c.dT := rfl

@[oom_hint] theorem M_upper : c.M ≤ 2 ^ c.M := Nat.lt_two_pow_self.le
@[oom_hint] theorem R0_upper : c.R0 ≤ 2 ^ c.R0 := Nat.lt_two_pow_self.le
@[oom_hint] theorem R_upper : c.R ≤ 2 ^ c.R := Nat.lt_two_pow_self.le
@[oom_hint] theorem dS_upper : c.dS ≤ 2 ^ c.dS := Nat.lt_two_pow_self.le

private theorem square (n : ℕ) (h : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ => rw [pow_succ 2]; nlinarith

@[oom_hint] theorem S_lower : c.S ≥ gap * c.dS := by
  have sq : c.dS ^ 2 ≤ c.S := square _ (by oom)
  oom

@[oom_hint] theorem dp_lower : c.dp ≥ gap * c.S := by oom
@[oom_hint] theorem dJ_lower : c.dJ ≥ gap * c.dp := by oom
@[oom_hint] theorem dT_lower : c.dT ≥ gap * c.dJ := by oom
@[oom_hint] theorem h_lower : c.h ≥ gap * c.dT := by oom

open Filter

def Large (k : ℕ) (P : Scale → Prop) : Prop :=
  ∀ᶠ M in atTop, ∀ᶠ R0 in atTop, ∀ᶠ R in atTop, ∀ᶠ dS in atTop,
  ∀ c : Scale, c.k = k → c.M = M → c.R0 = R0 → c.R = R → c.dS = dS → P c

namespace Large

variable {k : ℕ} {P Q : Scale → Prop}

theorem mono (h : Large k P) (f : ∀ c : Scale, c.k = k → P c → Q c) : Large k Q :=
  Eventually.mono h fun _ h => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h c e u v w x =>
    f c e (h c e u v w x)

theorem and (h : Large k P) (j : Large k Q) : Large k fun c => P c ∧ Q c := by
  unfold Large at *
  filter_upwards [h, j] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b
  filter_upwards [a, b] with _ a b c e u v w x
  exact ⟨a c e u v w x, b c e u v w x⟩

theorem exists_scale (h : Large k Q) (kpos : 1 ≤ k) : ∃ c : Scale, c.k = k ∧ Q c := by
  unfold Large at h
  obtain ⟨M, h, hk, hm⟩ := (h.and ((eventually_ge_atTop k).and
    (eventually_ge_atTop gap))).exists
  obtain ⟨R0, h, ha⟩ := (h.and (eventually_ge_atTop (gap * M))).exists
  obtain ⟨R, h, hb⟩ := (h.and (eventually_ge_atTop (gap * R0))).exists
  obtain ⟨dS, hQ, hc⟩ := (h.and (eventually_ge_atTop (gap * R))).exists
  let c : Scale := ⟨k, M, R0, R, dS, hk, kpos, hm, ha, hb, hc⟩
  exact ⟨c, rfl, hQ c rfl rfl rfl rfl rfl⟩

end Large

end Scale
end OAI.NumberTheory.HeckeWeil.Flats
