/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Param

open Filter

variable (p : Param)

/-- The factor 100 in L leaves at least 50 per dyadic step. -/
theorem L_lower : 50 * (p.t : ℝ) ≤ p.L := by
  have h : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  rw [L, Param.h, p.X_eq, Real.log_pow]
  nlinarith

theorem L_large : 1e100 ≤ p.L := by
  have ht : (10 : ℝ) ^ 100 ≤ p.t := by exact_mod_cast p.t_ge
  linarith [p.L_lower]

/-- A common envelope for the logarithmic losses, also at later dyadic steps.
With b = m / 120, we have 100m ≤ 2^(b+14). Even fifty such factors and
a constant up to 2^400 fit under 2^m. -/
theorem dyadic_envelope {m : ℕ} (hm : 10 ^ 100 ≤ m) :
    (1e120 : ℝ) * (100 * m) ^ 50 ≤ 2 ^ m := by
  have hm' : 10000 ≤ m := le_trans (by norm_num) hm
  have hk : 100 * m ≤ 2 ^ (m / 120 + 14) := by
    have := Nat.lt_two_pow_self (n := m / 120)
    rw [pow_add]
    omega
  have hconst : (10 : ℕ) ^ 120 ≤ 2 ^ 400 := by
    rw [show 120 = 60 * 2 by decide, show 400 = 200 * 2 by decide, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h : 10 ^ 120 * (100 * m) ^ 50 ≤ 2 ^ m :=
    calc 10 ^ 120 * (100 * m) ^ 50 ≤ 2 ^ 400 * (2 ^ (m / 120 + 14)) ^ 50 :=
          Nat.mul_le_mul hconst
            (Nat.pow_le_pow_left hk 50)
      _ = 2 ^ (400 + (m / 120 + 14) * 50) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [show (1e120 : ℝ) = 10 ^ 120 by norm_num]
  exact_mod_cast h

/-- Absorb logarithmic losses into a single power of X. -/
theorem absorb {a : ℝ} {k n : ℕ} (ha : a ≤ 1e120) (hk : k ≤ 50) (hn : 0 < n) :
    a * p.L ^ k ≤ p.X ^ n := by
  have hL : 1 ≤ p.L := le_trans (by norm_num) p.L_large
  have upper : p.L ≤ 100 * p.t := by
    rw [L, Param.h, p.X_eq, Real.log_pow]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc a * p.L ^ k ≤ 1e120 * (100 * p.t) ^ 50 := by
          refine mul_le_mul ha ?_ (by positivity) (by norm_num)
          exact (pow_le_pow_right₀ hL hk).trans (pow_le_pow_left₀ p.L_pos.le upper _)
    _ ≤ 2 ^ p.t := dyadic_envelope p.t_ge
    _ = p.X := p.X_eq.symm
    _ ≤ p.X ^ n := le_self_pow₀ p.one_lt_X.le hn.ne'

/-- Use ordinary integer powers of X for negative decimal powers of P. -/
theorem inv_power {c : ℝ} (n : ℕ) (h : (n : ℝ) = 100 * c) :
    p.P ^ (-c) = 1 / p.X ^ n := by
  rw [Real.rpow_neg p.P_pos.le, one_div, P, ← Real.rpow_natCast p.X 100,
    ← Real.rpow_mul p.X_pos.le, ← Real.rpow_natCast p.X n, h]
  norm_num

def T : ℝ := p.X ^ 30

def alpha : ℝ := p.T * p.L

def Pn : ℕ := pow2Aux (100 * p.t)

def A0 : ℕ := pow2Aux ((100 * C) * p.t)

theorem T_pos : 0 < p.T := pow_pos p.X_pos _

theorem alpha_pos : 0 < p.alpha := mul_pos p.T_pos p.L_pos

theorem log_P : Real.log p.P = p.L := by
  rw [P, L, h, Real.log_pow, mul_comm]
  norm_num

theorem Pn_dyadic : p.Pn = 2 ^ (100 * p.t) := (pow2Aux _).2

theorem A0_dyadic : p.A0 = 2 ^ ((100 * C) * p.t) := (pow2Aux _).2

theorem Pn_real : (p.Pn : ℝ) = p.P := by
  rw [Pn_dyadic, P, X, r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm 100 p.t]

theorem A0_real : (p.A0 : ℝ) = p.P ^ C := by
  rw [A0_dyadic, P, ← pow_mul, X, r_eq, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
    Nat.mul_comm (100 * C) p.t]

theorem Pn_pos : 0 < p.Pn := by rw [Pn_dyadic]; exact Nat.two_pow_pos _

theorem A0_pos : 0 < p.A0 := by rw [A0_dyadic]; exact Nat.two_pow_pos _

instance : NeZero p.Pn := ⟨p.Pn_pos.ne'⟩
instance : NeZero p.A0 := ⟨p.A0_pos.ne'⟩

theorem tendsto_T : Tendsto T large atTop := (tendsto_pow_atTop (by decide : 30 ≠ 0)).comp tendsto_X

instance : large.NeBot := by
  apply comap_neBot
  intro s hs
  obtain ⟨a, ha⟩ := eventually_atTop.1 hs
  obtain ⟨b, hb⟩ := exists_nat_gt (Real.exp 1e100)
  exact ⟨⟨max a b, hb.le.trans (by exact_mod_cast le_max_right a b)⟩, ha _ (le_max_left _ _)⟩

abbrev Digits := Fin p.d → ZMod p.W
abbrev Pkt (G : Type*) := p.Digits × G
abbrev Labels (G : Type*) := Fin p.d → G

variable {G : Type*} [AddCommGroup G]

def dotE (e : Fin p.d → ℤ) (g : p.Labels G) : G := ∑ i, e i • g i

def dotX (x : p.Digits) (g : p.Labels G) : G := p.dotE (fun i => (x i).val) g

/-- Ignores auxiliary y-letter. -/
def dotPkt (w : p.Pkt G) (g : p.Labels G) : G := p.dotX w.1 g

theorem dotE_add (e : Fin p.d → ℤ) (g h : p.Labels G)
    : p.dotE e (g + h) = p.dotE e g + p.dotE e h := by
  simp only [dotE, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem dotX_add (x : p.Digits) (g h : p.Labels G) : p.dotX x (g + h) = p.dotX x g + p.dotX x h :=
  p.dotE_add _ _ _

theorem dotPkt_add (w : p.Pkt G) (g h : p.Labels G)
    : p.dotPkt w (g + h) = p.dotPkt w g + p.dotPkt w h :=
  p.dotX_add _ _ _

end OAI.NumberTheory.ShaFiniteness.Param
