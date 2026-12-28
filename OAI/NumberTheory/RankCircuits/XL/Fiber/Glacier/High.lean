/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Charts
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier
open Auto Auto.GL2
open Nat (Primes)

open Finset

variable {q : Primes} {A : Type*} [AddCommGroup A] {n : ℕ} {F : Gq q → A}

/-- Trace/level hypotheses at high exponent, on local reads `F`. -/
structure Deep (n : ℕ) (F : Gq q → A) : Prop where
  hn : 2 ≤ n
  flag : AtFlag n F
  sym : Balanced F
  top : ∑ i : Fin q.val, F (upper (-(i.val / (q.val : ℚ_[q])))) = 0
  bot (g : Gq q) : ∑ i : Fin q.val, F (g * kin q (lower ((q.val : ℤ_[q]) ^ (n-1) * i.val))) = 0

private lemma digit_unit {i : Fin q.val} (h : i ≠ 0) : IsUnit (i.val : ℤ_[q]) := by
  rw [padic_isUnit_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (fun e => h (Fin.ext e))) i.isLt

-- Below the last level, adding a multiple of b leaves the valuation unchanged.
private lemma associated_shift (a b i : ℤ_[q]) (h : ¬b ∣ a) :
    Associated a (a + b * i) := by
  have shift : ¬b ∣ a + b * i := (dvd_add_left (dvd_mul_right b i)).not.mpr h
  have ha := (ValuationRing.dvd_total a b).resolve_right h
  have hs := (ValuationRing.dvd_total (a + b * i) b).resolve_right shift
  exact associated_of_dvd_dvd (dvd_add_self_left.mpr (ha.mul_right i))
    ((dvd_add_left (hs.mul_right i)).mp dvd_rfl)

private lemma summing {f : Fin q.val → A} (s : ∑ i, f i = 0)
    {x y : A} (a : f 0 = x) (b : ∀ i ≠ 0, f i = y) :
    x + (q.val - 1) • y = 0 := by
  rw [← add_sum_erase _ _ (mem_univ 0), a,
      sum_congr rfl (g := fun _ => y) (fun i hi => b i (mem_erase.mp hi).1)] at s
  simpa [card_erase_of_mem] using s

namespace Deep

variable (h : Deep n F)
include h

private lemma last :
    F 1 + (q.val - 1) • F (kin q (lower ((q.val : ℤ_[q]) ^ (n-1)))) = 0 := by
  apply summing (h.bot 1) (by simp)
  intro i e
  rw [one_mul]
  exact h.sym.unit h.flag _ (digit_unit e).unit

private lemma rim (t : ℤ_[q]) (ht : ¬ (q.val : ℤ_[q]) ^ (n-1) ∣ t) :
    q.val • F (kin q (lower t)) = 0 := by
  have all (i : Fin q.val) :
      F (kin q (lower t) * kin q (lower ((q.val : ℤ_[q]) ^ (n-1) * i.val))) =
      F (kin q (lower t)) := by
    obtain ⟨z, zt⟩ := associated_shift _ _ i.val ht
    rw [← map_mul, ← lower_add, ← zt]
    exact h.sym.unit h.flag _ z
  have hb := h.bot (kin q (lower t))
  simpa only [all, sum_const, card_univ, Fintype.card_fin] using hb

private lemma rim_or (t : ℤ_[q]) (ht : ¬(q.val : ℤ_[q]) ^ n ∣ t) :
    q.val • F (kin q (lower t)) = 0 ∨
    F 1 + (q.val - 1) • F (kin q (lower t)) = 0 := by
  by_cases hr : (q.val : ℤ_[q]) ^ (n - 1) ∣ t
  · right
    obtain ⟨u, rfl⟩ := hr
    -- At the last level the quotient is a unit, or else q^n would divide t.
    have hu : IsUnit u := by
      by_contra hn
      apply ht
      have hn' : 1 ≤ n := le_trans (by decide : 1 ≤ 2) h.hn
      conv_lhs => rw [← Nat.sub_add_cancel hn', pow_succ]
      exact mul_dvd_mul_left _ ((padic_not_isUnit q u).mp hn)
    rw [← hu.unit_spec, h.sym.unit h.flag _ hu.unit]
    exact h.last
  · exact Or.inl (h.rim t hr)

private lemma top_arc (ha : Arc F) :
    q.val • F 1 = (q.val - 1) • F (kin q (lower (q.val : ℤ_[q]))) := by
  let y := F (kin q (lower (q.val : ℤ_[q])))
  have s : F 1 + (q.val - 1) • (F 1 - y) = 0 := by
    apply summing h.top (by simp)
    intro i e
    -- All nonzero digits give the same upper read. Split only at 1/q.
    have scale := h.sym.upper_unit h.flag (1 / q.val) (-(digit_unit e).unit)
    rw [Units.val_neg, IsUnit.unit_spec, PadicInt.coe_neg, PadicInt.coe_natCast,
      mul_one_div, neg_div] at scale
    rw [scale, eq_sub_iff_add_eq]
    unfold y
    rw [kin_lower, PadicInt.coe_natCast]
    exact ha.base (one_div_mul_cancel (by exact_mod_cast q.property.ne_zero))
  rwa [smul_sub, ← add_sub_assoc, add_comm (F 1), ← succ_nsmul, Nat.sub_add_cancel q.property.pos,
    sub_eq_zero] at s

private lemma base_arc (ha : Arc F) :
    q.val ^ 2 • F 1 = 0 ∨ (q.val + 1) • F 1 = 0 := by
  have hz : (q.val : ℤ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  have notdvd : ¬ (q.val : ℤ_[q]) ^ n ∣ (q.val : ℤ_[q]) := by
    have nonunit : ¬IsUnit (q.val : ℤ_[q]) := (padic_not_isUnit ..).mpr dvd_rfl
    simpa only [pow_one] using
      (pow_dvd_pow_iff hz nonunit (n := n) (m := 1)).not.mpr (not_le.mpr h.hn)
  rcases h.rim_or _ notdvd with hz|hz
  · left
    rw [pow_two, mul_smul, h.top_arc ha, smul_comm, hz, smul_zero]
  · right
    rw [succ_nsmul, add_comm, h.top_arc ha, hz]

private lemma base_n (hf : NFixed F) : q.val • F 1 = 0 := by simpa [hf.base] using h.top

private lemma turn_n (hf : NFixed F) : q.val • F turn = 0 := by
  simpa [hf.w] using h.bot turn

end Deep

/-- Extend a tolerance to a multiple. -/
lemma annihilate {a b : ℕ} (d : a ∣ b) {x : A} (h : a • x = 0) :
    b • x = 0 := by obtain ⟨_, rfl⟩ := d; rw [mul_comm, mul_smul, h, smul_zero]

def slip (q : Primes) := (q.val ^ 2 * (q.val + 1)) * (q.val - 1)

lemma slip_pos (q : Primes) : 0 < slip q := by
  have := q.property.two_le
  unfold slip
  exact Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _) (by omega)) (by omega)

/-- A high new vector has vanishing reads (up to bounded tolerance). -/
lemma Deep.slip_zero (h : Deep n F) (hr : NFixed F ∨ Arc F) (k : Kq q) :
    slip q • F (kin q k) = 0 := by
  let b := q.val ^ 2 * (q.val + 1)
  have hb : q.val ∣ b := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hs : b ∣ slip q := dvd_mul_right _ _
  have hq := hb.trans hs
  have hb0 : b • F 1 = 0 := by
    rcases hr with hi|hi
    · exact annihilate hb (h.base_n hi)
    · rcases h.base_arc hi with ha|ha
      · exact annihilate (dvd_mul_right _ _) ha
      · exact annihilate (dvd_mul_left _ _) ha
  obtain ⟨t, ht⟩ := h.flag.chart k
  have low : slip q • F (kin q (lower t)) = 0 := by
    by_cases hd : (q.val : ℤ_[q]) ^ n ∣ t
    · rw [h.flag.low t hd]
      exact annihilate hs hb0
    rcases h.rim_or _ hd with e|e
    · exact annihilate hq e
    · have e' : b • (F 1 + (q.val - 1) • F (kin q (lower t))) = 0 := by rw [e, smul_zero]
      rwa [smul_add, hb0, zero_add, ← mul_smul] at e'
  rcases ht with e|e
  · rwa [e]
  rw [e]
  rcases hr with hi|hi
  · rw [kin_lower, hi.w]
    exact annihilate hq (h.turn_n hi)
  · rw [hi.skew, smul_neg, low, neg_zero]
