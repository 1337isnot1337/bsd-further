/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import OAI.NumberTheory.Amortize

/-!
# Midpoint-convex length profiles

This file proves common numerical consequences of the midpoint convexity
provided by the pencil relations.

A `Profile` is a function of width midpoint convex along step costs, bounded
above on each negative cone. It's automatically monotone. For continuity
we only need one-sided limits along fixed sums of step costs.

A capacity-bounded profile is one between zero and a constant times capacity
(for a given face). The deficit and ratio are then also monotone. Here we
compare on the tangent space, allowing two widths that only compare there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

open Filter Topology

variable {k : Kinds} (s : Shape k)

def Midpoint (rw : Bool) (f : HMat ℕ → ℝ) : Prop :=
  ∀ ⦃A w⦄, s.Valid rw A → s.Step rw w → f (A + w.wt) + f (A + w.wt) ≤ f A + f (A + w.wt + w.wt)

structure Profile (rw : Bool) (f : HMat ℕ → ℝ) : Prop where
  mid : s.Midpoint rw f
  bounded ⦃A⦄ : s.Valid rw A → ∃ K, ∀ ⦃B⦄, s.Valid rw B → B ≤ A → f B ≤ K

structure CapProfile (rw : Bool) (f : HMat ℕ → ℝ) (m : ℝ) (F : Face) : Prop where
  mid : s.Midpoint rw f
  face : s.IsFace F
  mass : 0 ≤ m
  nonneg ⦃A⦄ : s.Valid rw A → 0 ≤ f A
  le ⦃A⦄ : s.Valid rw A → f A ≤ m * s.cap F A

variable {s} {rw : Bool} {f : HMat ℕ → ℝ} {m : ℝ} {F : Face} {A B D : HMat ℕ} {w : Wall ℤ}

theorem Step.rat_smul (h : s.Step rw w) {r : ℚ} (hr : 0 ≤ r) : s.Step rw (r • w) := by
  have ht : (r • w).t = (r : ℝ) * w.t := by simp [Rat.smul_def]
  refine ⟨h.ray, ?_, ?_⟩
  · rw [ht]
    cases rw
    · exact (RatReal.cast r).mul h.scalar
    · trivial
  · rw [ht]
    exact mul_nonneg (by positivity) h.nonneg

theorem Steps.rat_smul (h : s.Steps rw A) {r : ℚ} (hr : 0 ≤ r) : s.Steps rw (r • A) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | tail _ hw ih =>
    rw [smul_add, ← Wall.wt_smul]
    exact ih.tail (hw.rat_smul hr)

namespace Midpoint

theorem line (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w) (x)
    : MidConvex x (fun t => f (A + t • w.wt)) := by
  intro y t _ ht
  simpa only [Wall.wt_smul, add_smul, add_assoc] using
    h (ha.add (hw.valid_wt.rat_smul y)) (hw.rat_smul ht.le)

theorem line_left (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w) {t : ℚ} (ht : t ≤ 0)
    : f A + t * (f (A + w.wt) - f A) ≤ f (A + t • w.wt) := by
  have H := (h.line ha hw t).chord le_rfl ht zero_le_one
  simp only [Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at H
  linear_combination H

theorem line_right (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w) {t : ℚ} (ht : 1 ≤ t)
    : f A + t * (f (A + w.wt) - f A) ≤ f (A + t • w.wt) := by
  have H := (h.line ha hw 0).chord le_rfl zero_le_one ht
  simp only [Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at H
  linear_combination H

end Midpoint

namespace Profile

theorem step (h : s.Profile rw f) (ha : s.Valid rw A) (hw : s.Step rw w) : f A ≤ f (A + w.wt) := by
  obtain ⟨K, hk⟩ := h.bounded ha
  refine le_of_amortized (K - f A) fun n _ => ?_
  have hn : (-n : ℚ) ≤ 0 := neg_nonpos.mpr n.cast_nonneg
  have hb :=
    hk (ha.add (hw.valid_wt.rat_smul (-n)))
      (add_le_of_nonpos_right <| by
        rw [← Rat.cast_smul_eq_qsmul ℝ]
        exact smul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) hw.steps.nonneg)
  have hl := h.mid.line_left ha hw hn
  push_cast at hl
  linarith only [hb, hl]

theorem steps (h : s.Profile rw f) (ha : s.Valid rw A) (hd : s.Steps rw D) : f A ≤ f (A + D) := by
  induction hd with
  | zero => rw [add_zero]
  | tail hd hw ih =>
    rw [← add_assoc]
    exact ih.trans (h.step (ha.add hd.valid) hw)

/-- The rise along a sum of k wall costs is at most k times the chord rise.
For the last wall, interpolate along that wall alone and bound its full
rise by the rise over all k walls. -/
theorem chord (h : s.Profile rw f) (hd : s.Steps rw D) :
    ∃ k : ℕ, ∀ ⦃A⦄, s.Valid rw A → ∀ ⦃t u : ℚ⦄, 0 ≤ t → t ≤ u →
      (u : ℝ) * (f (A + t • D) - f A) ≤ k * t * (f (A + u • D) - f A) := by
  induction hd with
  | zero => exact ⟨0, by simp⟩
  | @tail D w hd hw ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, fun A ha t u ht htu => ?_⟩
    have hu := ht.trans htu
    have v := ha.add (hd.valid.rat_smul t)
    have c := (h.mid.line v hw 0).chord le_rfl ht htu
    simp only [Rat.cast_zero, zero_smul, add_zero] at c
    have inc := h.steps ha (hd.rat_smul ht)
    have last := h.steps (ha.add (hd.valid.rat_smul u)) ((hw.rat_smul hu).steps)
    have top := h.steps (v.add (hw.valid_wt.rat_smul u)) (hd.rat_smul (sub_nonneg.mpr htu))
    rw [add_right_comm _ _ ((u - t) • D), add_assoc A _ ((u - t) • D),
      ← add_smul, add_sub_cancel] at top
    rw [Wall.wt_smul] at last
    simp only [smul_add, ← add_assoc, Nat.cast_succ]
    have ht' : 0 ≤ (t : ℝ) := by positivity
    linarith only [c, hk ha ht htu, mul_le_mul_of_nonneg_left (add_le_add top inc) ht',
      mul_le_mul_of_nonneg_left last (show 0 ≤ (k : ℝ) * t from by positivity)]

theorem tendsto_steps (h : s.Profile rw f) (ha : s.Valid rw A) (hd : s.Steps rw D)
    : Tendsto (fun t : ℚ => f (A + t • D)) (𝓝[>] 0) (𝓝 (f A)) := by
  obtain ⟨k, hk⟩ := h.chord hd
  have hc : Continuous (fun t : ℚ => f A + k * (t : ℝ) * (f (A + D) - f A)) := by fun_prop
  have hi := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  simp only [ContinuousWithinAt, Rat.cast_zero, mul_zero, zero_mul, add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [self_mem_nhdsWithin] with t hp
    exact h.steps ha (hd.rat_smul (le_of_lt hp))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (zero_lt_one : (0 : ℚ) < 1))] with t hp h1
  simpa only [Rat.cast_one, one_smul, one_mul, sub_le_iff_le_add'] using hk ha (le_of_lt hp) h1

end Profile

/-! ## Steps around a positive buffer -/

theorem steps_add_buffer (hd : s.Valid rw D) (hn : 0 ≤ D) {t : ℚ} (tp : 0 < t)
    : s.Steps rw (D + t • s.I) := by
  apply (hd.add ((s.valid_self rw).rat_smul t)).steps_of_strict
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (HMat.strict_smul_self s.I (show (0 : ℝ) < t by positivity)).mono (le_add_of_nonneg_left hn)

/-- Continuity of capacity along the positive buffer. -/
theorem IsFace.tendsto_buffer (hf : s.IsFace F) (A : HMat ℕ)
    : Tendsto (fun t : ℚ => s.cap F (A + t • s.I)) (𝓝[>] 0) (𝓝 (s.cap F A)) := by
  simp_rw [← Rat.cast_smul_eq_qsmul ℝ]
  have hc : Continuous (fun t : ℚ => A + (t : ℝ) • s.I) := by fun_prop
  simpa [ContinuousWithinAt, Function.comp_def] using
    (hf.continuous_cap.comp hc).continuousWithinAt (s := Set.Ioi 0) (x := 0)

theorem IsFace.steps_of_tle
    (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B) (hle : F.cost.TLe A B)
    {t : ℚ} (ht : 0 < t)
    : ∃ n : ℕ, s.Steps rw ((B + t • s.I + n • F.cost) - A) := by
  have ev :=
    hf.isCost.eventually_le_padding ha.rowLE hb.rowLE hle (show 0 < ((t / 2 : ℚ) : ℝ) by positivity)
  obtain ⟨n, le⟩ := (tendsto_natCast_atTop_atTop.eventually ev).exists
  rw [Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul] at le
  refine ⟨n, ?_⟩
  have hv := hb.add ((s.valid_self rw).rat_smul (t / 2))
  rw [← add_halves t, add_smul, ← add_assoc, add_right_comm _ (_ • s.I), add_sub_right_comm]
  exact steps_add_buffer ((hv.add ((hf.valid_cost.ofRat rw).nsmul n)).sub ha) (sub_nonneg.mpr le)
    (half_pos ht)

/-- The profile is bounded on negative cones for the tangent order. -/
def TBounded (s : Shape k) (rw : Bool) (f : HMat ℕ → ℝ) (F : Face) : Prop :=
  ∀ ⦃A⦄, s.Valid rw A → ∃ K, ∀ ⦃B⦄, s.Valid rw B → F.cost.TLe B A → f B ≤ K

namespace TBounded

theorem profile (h : s.TBounded rw f F) (mid : s.Midpoint rw f) : s.Profile rw f where
  mid := mid
  bounded _ ha := by
    obtain ⟨K, hk⟩ := h ha
    exact ⟨K, fun _ hb le => hk hb (.of_le le)⟩

theorem eq_steps
    (h : s.TBounded rw f F) (mid : s.Midpoint rw f) (ha : s.Valid rw A) (hd : s.Steps rw D)
    (le : F.cost.TLe D 0)
    : f (A + D) = f A := by
  have hp := h.profile mid
  refine le_antisymm ?_ (hp.steps ha hd)
  obtain ⟨K, hK⟩ := h ha
  obtain ⟨k, hk⟩ := hp.chord hd
  refine le_of_amortized (k * (K - f A)) fun n hn => ?_
  have el := (HMat.TLe.refl F.cost A).add (le.smul (Nat.cast_nonneg (α := ℝ) n))
  rw [smul_zero, add_zero] at el
  have hN := hK (ha.add (hd.valid.rat_smul n)) (by simpa only [Nat.cast_smul_eq_nsmul] using el)
  have c := hk ha zero_le_one (show 1 ≤ (n : ℚ) by exact_mod_cast hn)
  simp only [one_smul, Rat.cast_one, mul_one, Rat.cast_natCast] at c
  linarith only [c, mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) k)]

/-- Transfer any continuous statistic of value and capacity from wall steps
to the tangent order. Only continuity at the target is needed. -/
theorem mono_of_step
    (h : s.TBounded rw f F) (mid : s.Midpoint rw f) (hf : s.IsFace F)
    (g : ℝ → ℝ → ℝ)
    (step : ∀ {A w},
      s.Valid rw A → s.Step rw w → g (f A) (s.cap F A) ≤ g (f (A + w.wt)) (s.cap F (A + w.wt)))
    (ha : s.Valid rw A) (hb : s.Valid rw B) (le : F.cost.TLe A B)
    (hc : ContinuousAt (fun z : ℝ × ℝ => g z.1 z.2) (f B, s.cap F B))
    : g (f A) (s.cap F A) ≤ g (f B) (s.cap F B) := by
  have lim := ((h.profile mid).tendsto_steps hb (s.steps_self.ofRat _)).prodMk_nhds
    (hf.tendsto_buffer B)
  apply ge_of_tendsto (hc.tendsto.comp lim)
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨n, hn⟩ := hf.steps_of_tle ha hb le ht
  let X := B + t • s.I
  have hx := hb.add ((s.valid_self rw).rat_smul t)
  have e : F.cost.TEq (X + n • F.cost) X := by
    simpa only [Nat.cast_smul_eq_nsmul] using F.cost.teq_add_smul X (n : ℝ)
  have eq := h.eq_steps mid hx (D := n • F.cost)
    (by rw [← Nat.cast_smul_eq_nsmul ℚ]; exact (hf.steps.ofRat rw).rat_smul (by positivity))
    (by simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using (F.cost.teq_self_zero.smul n).tle)
  change _ ≤ g (f X) (s.cap F X)
  rw [← eq, ← hf.cap_congr e]
  refine hn.reach (P := fun Y => g (f A) (s.cap F A) ≤ g (f Y) (s.cap F Y)) le_rfl ?_
  intro Y w hy hw _ ih
  exact ih.trans (step (by simpa using ha.add hy.valid) hw)

theorem congr
    (h : s.TBounded rw f F) (mid : s.Midpoint rw f) (hf : s.IsFace F) (ha : s.Valid rw A)
    (hb : s.Valid rw B) (e : F.cost.TEq A B)
    : f A = f B := by
  have le {A B} := h.mono_of_step (A := A) (B := B) mid hf (fun x _ => x) (h.profile mid).step
  exact (le ha hb e.tle continuousAt_fst).antisymm (le hb ha e.symm.tle continuousAt_fst)

end TBounded

theorem IsFace.cap_line_pos (h : s.IsFace F) (hw : s.Step rw w) (hp : 0 < s.cap F A) (t : ℝ)
    : s.cap F (A + t • w.wt) = max (s.cap F A + t * (s.cap F (A + w.wt) - s.cap F A)) 0 := by
  unfold Shape.cap
  rw [Wall.wt, smul_smul]
  by_cases hv : w.v.RowLE F.cost.mat
  · rw [h.isCost.capacity_ray_const A hv, h.isCost.capacity_ray_const A hv, sub_self, mul_zero,
      add_zero, max_eq_left hp.le]
  rw [h.isCost.capacity_ray_of_pos hp hw.ray.rowLE hv,
    h.isCost.capacity_ray_of_pos hp hw.ray.rowLE hv w.t]
  have hn := (h.isCost.add (HMat.isCost_sq s.nonneg hw.ray.rowLE)).capacity_nonneg A
  rw [max_eq_left (add_nonneg hp.le (mul_nonneg hw.nonneg hn)), add_sub_cancel_left, mul_assoc]

namespace CapProfile

theorem tBounded (h : s.CapProfile rw f m F) : s.TBounded rw f F := by
  intro A _
  exact ⟨
    m * s.cap F A,
    fun _ hb tle => (h.le hb).trans <| mul_le_mul_of_nonneg_left (h.face.cap_mono_tle tle) h.mass
  ⟩

theorem profile (h : s.CapProfile rw f m F) : s.Profile rw f := h.tBounded.profile h.mid

theorem congr
    (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hb : s.Valid rw B) (e : F.cost.TEq A B)
    : f A = f B :=
  h.tBounded.congr h.mid h.face ha hb e

theorem eq_zero (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hz : s.cap F A = 0) : f A = 0 := by
  apply le_antisymm _ (h.nonneg ha)
  simpa only [hz, mul_zero] using h.le ha

theorem deficit_step (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hw : s.Step rw w)
    : m * s.cap F A - f A ≤ m * s.cap F (A + w.wt) - f (A + w.wt) := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [h.eq_zero ha hz.symm, ← hz, mul_zero, sub_self]
    exact sub_nonneg.mpr (h.le (ha.add_wt hw))
  suffices f (A + w.wt) - f A ≤ m * (s.cap F (A + w.wt) - s.cap F A) by linarith only [this]
  refine le_of_amortized (m * s.cap F A - f A) fun n hn => ?_
  have t := (h.mid.line_right ha hw (show 1 ≤ (n : ℚ) by exact_mod_cast hn)).trans
    (h.le (ha.add (hw.valid_wt.rat_smul n)))
  have inc := h.face.cap_mono (le_add_of_nonneg_right (a := A) hw.steps.nonneg)
  rw [← Rat.cast_smul_eq_qsmul ℝ, h.face.cap_line_pos hw hp, Rat.cast_natCast,
    max_eq_left (add_nonneg hp.le (mul_nonneg (by positivity) (sub_nonneg.mpr inc)))] at t
  linarith only [t]

private theorem left
    (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hw : s.Step rw w) {t : ℝ} (ht : t < 0)
    : f A + t * (f (A + w.wt) - f A) ≤ m * s.cap F (A + t • w.wt) := by
  let U := {x : ℝ | 0 ≤ x} ∪ {x | f A + x * (f (A + w.wt) - f A) ≤ m * s.cap F (A + x • w.wt)}
  have : t ∈ U := by
    apply Rat.denseRange_cast.induction_on t (p := fun x => x ∈ U)
    · exact isClosed_Ici.union (isClosed_le (by fun_prop)
        (continuous_const.mul (h.face.continuous_cap.comp (by fun_prop))))
    · intro r
      rcases le_total 0 r with hr | hr
      · left; rw [Set.mem_ofPred]; exact_mod_cast hr
      right
      rw [Set.mem_ofPred, Rat.cast_smul_eq_qsmul]
      exact (h.mid.line_left ha hw hr).trans (h.le (ha.add (hw.valid_wt.rat_smul r)))
  exact this.resolve_left ht.not_ge

theorem ratio_nonneg (h : s.CapProfile rw f m F) (ha : s.Valid rw A) : 0 ≤ f A / s.cap F A :=
  div_nonneg (h.nonneg ha) (h.face.cap_nonneg A)

theorem ratio_step (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hw : s.Step rw w)
    : f A / s.cap F A ≤ f (A + w.wt) / s.cap F (A + w.wt) := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact h.ratio_nonneg (ha.add_wt hw)
  have le := h.face.cap_mono (le_add_of_nonneg_right (a := A) hw.steps.nonneg)
  rcases le.eq_or_lt with eq | gt
  · rw [← eq]
    exact div_le_div_of_nonneg_right (h.profile.step ha hw) hp.le
  rw [div_le_div_iff₀ hp (hp.trans gt)]
  let D := s.cap F (A + w.wt) - s.cap F A
  have pos : 0 < D := sub_pos.mpr gt
  have hl := h.left ha hw (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) pos)
  rw [h.face.cap_line_pos hw hp, div_mul_cancel₀ _ pos.ne', add_neg_cancel, max_self, mul_zero,
      div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ pos.ne', div_le_iff₀ pos, zero_mul]
    at hl
  dsimp only [D] at hl
  linarith only [hl]

theorem deficit_mono
    (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hb : s.Valid rw B) (le : F.cost.TLe A B)
    : m * s.cap F A - f A ≤ m * s.cap F B - f B :=
  h.tBounded.mono_of_step h.mid h.face (fun x c => m * c - x) h.deficit_step ha hb le (by fun_prop)

theorem ratio_mono
    (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hb : s.Valid rw B) (le : F.cost.TLe A B)
    : f A / s.cap F A ≤ f B / s.cap F B := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact h.ratio_nonneg hb
  exact h.tBounded.mono_of_step h.mid h.face (· / ·) h.ratio_step ha hb le
    (continuousAt_fst.div continuousAt_snd (hp.trans_le (h.face.cap_mono_tle le)).ne')

end CapProfile
end OAI.NumberTheory.BSD.RADCOM.C05.Shape
