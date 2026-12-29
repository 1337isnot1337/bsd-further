/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Swap

/-!
# Paying for lowering all tail columns

Track gain along a trajectory, with small cost per step even for
large powers. Estimate the paired-swap bound using convexity and
rapid decay of volume excess. Use the next volume difference to pay
for the midpoint error. The step size grows quadratically so that the
decay compensates exactly for the square of each step.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open Real

noncomputable section

/-- Small tail bound on volume excess before taking powers. -/
@[expose]
public def Decay (v : ℝ → ℝ) : Prop := ∀ q : ℝ, -1 ≤ q → (2 + q) ^ 4 * v q ≤ 10 ^ (-8 : ℤ)

namespace Pay

/-- The power is positive and the volume excess decays along the trajectory. -/
private structure Law (m : ℝ) (v k : ℝ → ℝ) : Prop where
  one_le : 1 ≤ m
  nn (q) : 0 ≤ v q
  decay : Decay v
  cv : ConvexOn ℝ Set.univ v
  anti : Antitone v
  step (q d : ℝ)
    : k (q + d) ≤ k q + 0.0002 + 2 * m * (v q + v (q + d) - 2 * v (q + d / 2 + 1000 * d ^ 2))

namespace Law

variable {m : ℝ} {v k : ℝ → ℝ} (l : Law m v k)

include l

private lemma slide {q x d : ℝ} (hx : q ≤ x) (hd : 0 ≤ d) :
    v x ≤ v (x+d) + d * v (q-1) := by
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have h := l.cv.slope_mono_adjacent trivial trivial (sub_one_lt x) (lt_add_of_pos_right x hd)
  rw [sub_sub_cancel, div_one, add_sub_cancel_left, le_div_iff₀ hd] at h
  linear_combination h + d * l.anti (sub_le_sub_right hx 1) + d * l.nn x

/-- The second forward difference pays the midpoint error. Increasing the
next step by at most four times the squared step only costs a slide. -/
private lemma pay_step {q d y : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (he : m * d ^ 2 = (1 + q) ^ 4) (hy : y ≤ q + 2 * d + 4 * d ^ 2) :
    k (q + d) + 2 * m * (v (q + d) - v y) ≤ k q + 2 * m * (v q - v (q + d)) + 0.00025 := by
  have hm := zero_le_one.trans l.one_le
  have mid := l.cv.2 (Set.mem_univ (q + d / 2)) (Set.mem_univ (q + 2 * d))
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  simp only [smul_eq_mul, show 2 / 3 * (q + d / 2) + 1 / 3 * (q + 2 * d) = q + d by ring] at mid
  have err := l.decay (q - 1) (by linarith)
  rw [show 2 + (q - 1) = 1 + q by ring, ← he] at err
  norm_num at err
  have h₁ := l.slide (show q ≤ q + d / 2 by linarith) (by positivity : 0 ≤ 1000 * d ^ 2)
  have h₂ := l.slide (show q ≤ q + 2 * d by linarith) (by positivity : 0 ≤ 4 * d ^ 2)
  linear_combination l.step q d + 6 * m * mid + 4 * m * h₁ + 2 * m * h₂ +
    2 * m * l.anti hy + 4008 * err

/-- A step of length `(1 + q)² / √m` spends at least one unit of the
remaining budget `2√m / (1 + q)` until the tail is negligible. -/
private lemma close : ∃ q, k q + m * v q ≤ k 0 + 0.001 * √m := by
  have hm := zero_le_one.trans l.one_le
  have hb : 1 ≤ √m := by simpa using sqrt_le_sqrt l.one_le
  have hp : 0 < √m := by linarith
  let d (q : ℝ) := (1 + q) ^ 2 / √m
  let t (q : ℝ) := 2 * √m / (1 + q)
  have go (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (h : t q < n) :
      ∃ z, k z + m * v z ≤ k q + 2 * m * (v q - v (q + d q)) + 0.00025 * t q + 0.00000001 := by
    induction n generalizing q with
    | zero =>
      rw [Nat.cast_zero] at h
      exact False.elim (not_lt_of_ge (by unfold t; positivity) h)
    | succ n ih =>
      have hd : 0 ≤ d q := by unfold d; positivity
      by_cases stop : √m ≤ 1 + q
      · have small : m ≤ (2 + q) ^ 4 := (sqrt_le_iff.mp stop).2.trans
          ((show (1 + q) ^ 2 ≤ (2 + q) ^ 2 by gcongr; linarith).trans
            (pow_le_pow_right₀ (by linarith) (by decide)))
        have tail := (mul_le_mul_of_nonneg_right small (l.nn q)).trans (l.decay q (by linarith))
        norm_num at tail
        refine ⟨q, ?_⟩
        linarith [mul_nonneg hm (sub_nonneg.mpr (l.anti (show q ≤ q + d q by linarith))),
          show 0 ≤ t q by unfold t; positivity]
      have size : d q * √m = (1 + q) ^ 2 := div_mul_cancel₀ _ hp.ne'
      have short : d q ≤ 1 + q := by
        apply (div_le_iff₀ hp).mpr
        nlinarith
      have drop : t (q + d q) + 1 ≤ t q := by
        unfold t
        field_simp
        nlinarith
      rw [Nat.cast_succ] at h
      obtain ⟨z, hz⟩ := ih (add_nonneg hq hd) (by linarith)
      have growth : d (q + d q) ≤ d q + 4 * (d q) ^ 2 := by
        apply (div_le_iff₀ hp).mpr
        have h : 2 * (1 + q) + d q ≤ 4 * (1 + q) ^ 2 := by nlinarith
        linarith only [size, congrArg (· * d q) size, mul_le_mul_of_nonneg_right h hd]
      have step := l.pay_step hq hd (y := q + d q + d (q + d q)) (by
        rw [← sq_sqrt hm, ← mul_pow, mul_comm, size]; ring) (by linarith)
      exact ⟨z, by linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t 0)
  obtain ⟨q, hq⟩ := go n le_rfl hn
  have h₁ := l.slide (q := 0) le_rfl (show 0 ≤ d 0 by unfold d; positivity)
  have h₂ := l.decay (-1) le_rfl
  norm_num [t] at hq h₁ h₂
  have he : m * d 0 = √m := by unfold d; field_simp; rw [sq_sqrt hm]; ring
  exact ⟨q, by linear_combination hq + 2 * m * h₁ + 2 * m * d 0 * h₂ + 0.00000002 * he +
    0.00049998 * hb⟩

end Law
end Pay

open OAI.NumberTheory.HeckeWeil T QBox Filter

variable (f : Fare)

private lemma replace_tail {A E : Type} [Finite A] [Finite E] [Nonempty A]
    {u : QBox A E} (hu : u.Full) (hw : f.w u = 0)
    (v : QBox A E) (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail u v (4 * f.h * q)))) (p : A ≃ A)
    (J : Type) [Fintype J] [Nonempty J] :
    let x := u.concat v
    f.w ((u.power J).concat ((u.perm p).power J)) ≤
      f.w ((x.power J).concat ((x.perm p).power J)) - Fintype.card J * f.w x +
        0.001 * √(Fintype.card J) := by
  intro x
  have hm : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have law : Pay.Law (Fintype.card J) (fun q => f.w (trail u v (4 * f.h * q)))
      (fun q => f.costAt u v J p (4 * f.h * q)) := by
    refine ⟨hm, fun q => ?_, hd, ⟨convex_univ, ?_⟩, ?_, fun q d => ?_⟩
    · exact hw.symm.le.trans (f.w_mono hu (le_concat_left ..))
    · intro a _ b _ c d hc hd e
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, show 4 * f.h * (c * a + d * b) = c • (4 * f.h * a) + d • (4 * f.h * b) by
        simp only [smul_eq_mul]; ring]
      exact (f.trail_convex u v hu).2 (Set.mem_univ _) (Set.mem_univ _) hc hd e
    · exact fun a b e => f.trail_anti u v hu (mul_le_mul_of_nonneg_left e
        (mul_nonneg (by norm_num) f.pos.le))
    · rw [mul_add (4 * f.h) q d]
      refine (f.step_raw u v hu p (4 * f.h * q) (4 * f.h * d)).trans
        (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
          (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (f.trail_anti u v hu ?_) (by norm_num)))
          (by positivity)))
      have e : (4 * f.h) ^ 2 ≤ 4 * f.h := by nlinarith [f.pos]
      linear_combination 1000 * d ^ 2 * e
  obtain ⟨q,hq⟩ := law.close
  have hx := f.bound_bare (J := J) u v hu p (4 * f.h * q)
  have hc := hx.trans hq
  simp only [costAt, mul_zero, trail_zero, w_power _ (hu.concat v)] at hc
  exact hc

/-- The switch can ignore an arbitrary background alphabet. On every power
it contributes the same outer wire to both alternatives and has price zero. -/
public lemma power_pay
    {D B : Type} [Fintype D] [Fintype B] [Nonempty D] [Nonempty B]
    (v : QBox (D × D × B) (D × B)) (p : Equiv.Perm (D × D × B))
    (hp : ∀ i j b, p (i, j, b) = (j, i, b))
    (he : f.h * √(log (Fintype.card D)) = 0.5)
    (hh : f.h ≤ 0.00001)
    (hd : Decay (fun q => f.w (trail (band D (D × B)) v (4 * f.h * q)))) :
    let x := (band D (D × B)).concat v
    let y := x.perm p
    ∀ᶠ m : ℕ in atTop, ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J = m →
      m * f.w x + 0.1 * √m ≤ f.w ((x.power J).concat (y.power J)) := by
  intro x y
  filter_upwards [f.gain_big_swap D B p hp he] with m hm J _ _ e
  subst m
  have h := (hm J rfl).trans (f.replace_tail (full_band D (D × B)) (f.w_band ..) v hh hd p J)
  linarith [sqrt_nonneg (Fintype.card J)]

end
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
