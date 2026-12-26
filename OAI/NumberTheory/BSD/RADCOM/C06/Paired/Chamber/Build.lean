/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-! Producing two shrinking chambers.

Choose a common rational root `r` tending to zero. At lower endpoint `x`,
choose a positive rational `z` tending to `√(exp x)` from below. The scales
are `s = r²` and `c = z² s`. After cancelling `s`, the two ratios in
`Shrinks` only need the limits of these squares, with no relative rate.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired.Chamber
open Filter Topology

def scaleSq (r : ℕ → ℚ) (n : ℕ) : ℝ := (r n : ℝ) ^ 2

variable {r : ℕ → ℚ} (hr : ∀ n, (r n : ℝ) ∈ Set.Ioo 0 (1 / 2 : ℝ))

include hr in
lemma small (n : ℕ) : scaleSq r n ≤ 0.54 :=
  (pow_le_pow_left₀ (hr n).1.le (hr n).2.le 2).trans (by norm_num)

variable (x : ℝ) {a : ℝ} (ha : 0 < a) (z : ℕ → ℚ)

def make (n : ℕ) : Chamber where
  B := ⟨.ofEll x (scaleSq r n) (pow_pos (hr n).1 _) (small hr n),
    a * (scaleSq r n) ^ 2, by positivity⟩
  ry := r n
  rz := z n * r n
  e := (scaleSq z n - scaleSq r n) * scaleSq r n

lemma make_s (n : ℕ) : ((make hr x ha z n).s : ℝ) = scaleSq r n := by
  simp [make, s, scaleSq]

lemma make_c (n : ℕ) : ((make hr x ha z n).c : ℝ) = scaleSq z n * scaleSq r n := by
  simp [make, c, scaleSq, mul_pow]

/-- The lower price after factoring out the vertical scale. -/
def floorTerm (n : ℕ) : ℝ :=
  scaleSq z n - scaleSq r n - (make hr x ha z n).B.nuHi * (a * scaleSq r n)

lemma floor_eq (n : ℕ) :
    (make hr x ha z n).e - (make hr x ha z n).B.nuHi * (make hr x ha z n).B.h =
      floorTerm hr x ha z n * scaleSq r n := by
  simp only [make, floorTerm]
  ring

lemma good_make (n : ℕ) (hz : (z n : ℝ) ∈ Set.Ioo 0 (Real.sqrt (Real.exp x)))
    (mass : (make hr x ha z n).B.mass ≤ 1)
    (quarter : (make hr x ha z n).B.nuHi / 4 + scaleSq z n / 4 ≤ floorTerm hr x ha z n) :
    (make hr x ha z n).Good := by
  have pos : 0 < scaleSq r n := pow_pos (hr n).1 _
  have rp := Rat.cast_pos.mp (hr n).1
  refine
    { mass_pos := (make hr x ha z n).B.mass_pos.mpr (mul_pos ha (pow_pos pos _))
      mass_le := mass
      ry_pos := rp
      rz_pos := mul_pos (Rat.cast_pos.mp hz.1) rp
      scale := ?_
      level := ?_
      quarter := ?_ }
  · have bound : scaleSq z n ≤ Real.exp x :=
      (pow_le_pow_left₀ hz.1.le hz.2.le 2).trans_eq
        (Real.sq_sqrt (Real.exp_pos x).le)
    rw [make_c, make_s]
    exact mul_le_mul_of_nonneg_right bound pos.le
  · rw [make_c]
    exact mul_lt_mul_of_pos_right (sub_lt_self _ pos) pos
  · rw [floor_eq, make_s, make_c]
    apply le_trans _ (mul_le_mul_of_nonneg_right quarter pos.le)
    exact le_of_eq (by ring)

lemma exists_side {L : Filter ℕ} (h : L ≤ atTop) (lim : Tendsto (scaleSq r) L (𝓝 0)) :
    ∃ z, Shrinks L (make hr x ha z) := by
  obtain ⟨z, _, hz, tends⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    Rat.cast_mono (Real.sqrt_pos.mpr (Real.exp_pos x))
  have factor : Tendsto (scaleSq z) L (𝓝 (Real.exp x)) := by
    simpa only [Real.sq_sqrt (Real.exp_pos x).le] using! (tends.mono_left h).pow 2
  have hi : Tendsto (fun n => (make hr x ha z n).B.nuHi) L (𝓝 (Real.exp x)) := by
    change Tendsto (fun n => Real.exp (x + scaleSq r n)) _ _
    simpa using ((tendsto_const_nhds (x := x)).add lim).rexp
  have low : Tendsto (floorTerm hr x ha z) L (𝓝 (Real.exp x)) := by
    unfold floorTerm
    simpa using (factor.sub lim).sub (hi.mul (lim.const_mul a))
  have pos (n) : 0 < scaleSq r n := pow_pos (hr n).1 _
  have mass : Tendsto (fun n => (make hr x ha z n).B.mass) L (𝓝 0) := by
    simp only [Box.mass, make, Band.ell_ofEll]
    simpa using ((lim.pow 2).const_mul a).mul lim
  have quarter := ((hi.div_const 4).add (factor.div_const 4)).eventually_lt low
    (by linarith [Real.exp_pos x])
  refine ⟨z, {
    good := ?_
    s := by simpa only [make_s] using lim
    c := by simpa only [make_c, mul_zero] using factor.mul lim
    packet := ?_
    ratio := ?_
    low := ?_ }⟩
  · filter_upwards [quarter, mass.eventually (gt_mem_nhds zero_lt_one)] with n q m
    exact good_make hr x ha z n (hz n) m.le q.le
  · intro A
    simp only [make_s]
    simp only [make, Band.ell_ofEll, Band.nuLo, Band.lo_ofEll]
    have t := ((lim.const_mul a).add (lim.mul_const A)).const_mul (Real.exp x)
    simp only [mul_zero, zero_mul, add_zero] at t
    apply t.congr
    intro n
    rw [sq, ← mul_assoc a, mul_div_cancel_right₀ _ (pos n).ne']
  · simp only [make_s, make_c, mul_div_mul_right _ _ (pos _).ne']
    simpa using! hi.div factor (Real.exp_pos _).ne'
  · simp only [floor_eq, make_c, mul_div_mul_right _ _ (pos _).ne']
    simpa using! low.div factor (Real.exp_pos _).ne'

/-- Two aligned shrinking chambers with common vertical scale. -/
public lemma exists_shrinks (p : Nat.Primes) {L : Filter ℕ} (h : L ≤ atTop) :
    ∃ K K', Shrinks L K ∧ Shrinks L K' ∧ ∀ n, (K n).Double (K' n) p := by
  obtain ⟨r, _, hr, tends⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt
    Rat.cast_mono (by norm_num : (0 : ℝ) < 1 / 2)
  have lim : Tendsto (scaleSq r) L (𝓝 0) := by
    simpa using! (tends.mono_left h).pow 2
  obtain ⟨z, lower⟩ := exists_side hr 0 zero_lt_one h lim
  obtain ⟨z', upper⟩ := exists_side hr (logPrime p) zero_lt_two h lim
  refine ⟨_, _, lower, upper, fun n => ?_⟩
  exact
    { root := rfl
      band := by
        ext
        all_goals simp [make, add_comm]
      thick := by simp [make] }

end OAI.NumberTheory.BSD.RADCOM.Paired.Chamber
