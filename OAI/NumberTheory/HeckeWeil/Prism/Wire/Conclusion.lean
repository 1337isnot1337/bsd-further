/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Ideal

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real

variable {R : Type} [Fintype R] [Nonempty R]
variable (v : Studio R)

/-- Universal comparison constant. -/
def universal := 26 + 2 * readingC + 2 * moment

lemma universal_nonneg : 0 ≤ universal := by
  unfold universal
  linarith [readingC_nonneg, moment_nonneg]

variable [WidthRules] [SaleAPI] [Price.ScoreRules] [Law.VolRules]
variable (P : Price Site (Tariff.cold ℚ))

lemma wire_pair (pos : 0 < v.W) {x y : Plane} (hx : v.Covers x) (hy : v.Covers y) :
    V (R := R) P x - quoteAt x √v.L ≤
      V (R := R) P y - quoteAt y √v.L + universal * v.b := by
  have t : 12 * rexp v.Rlog ≤ 24 := by linarith [v.exp_R, v.ν_le]
  have w : v.W ≤ v.b := le_mul_of_one_le_right pos.le v.D_one
  unfold universal
  linarith [v.range P pos hx hy, v.readout_le hx hy,
    mul_le_mul_of_nonneg_right t pos.le, mul_le_mul_of_nonneg_right w readingC_nonneg]

lemma wire :
    |V (R := R) P v.a - quoteAt v.a √v.L| ≤ universal * v.b := by
  have h : V (R := R) P 0 = quoteAt 0 √v.L := by rw [quote_home, V, baseline]
  rcases v.W_nonneg.eq_or_lt with e | pos
  · have z : v.a = 0 := norm_eq_zero.mp (v.W_eq.symm.trans e.symm)
    rw [z, h]
    simp [b, ← e]
  · rw [abs_le]
    constructor <;> linarith [v.wire_pair P pos v.self v.home, v.wire_pair P pos v.home v.self]

instance wireAPI : WireAPI where
  vol_sub_call := by
    refine ⟨2 * universal, mul_nonneg (by norm_num) universal_nonneg, ?_⟩
    intro R fin ne P a
    let := Fintype.ofFinite R
    let v : Studio R := ⟨a⟩
    have h := v.wire P
    rw [V, quote_call] at h
    refine h.trans_eq ?_
    unfold b D L d
    rw [v.W_eq]
    ring

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
