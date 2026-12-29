/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Velocity.Law
import OAI.NumberTheory.BSD.RADCOM.Midpoint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

open MeasureTheory Filter Topology

def hinge (x : ℝ) : ℝ := (max x 0) ^ 2
lemma hinge_mono : Monotone hinge :=
  fun _ _ h => pow_le_pow_left₀ (le_max_right ..) (max_le_max_right 0 h) 2
lemma hinge_split (x y : ℝ) : hinge (x-y) + hinge (y-x) = (x-y)^2 := by
  have neg : max (y - x) 0 = -min (x - y) 0 := by
    simpa using max_neg_neg (x - y) 0
  unfold hinge
  rw [neg, neg_sq]
  calc
    _ = (x - y) ^ 2 + 0 ^ 2 := fn_max_add_fn_min (fun t : ℝ => t ^ 2) (x - y) 0
    _ = _ := by norm_num

/-- The gap above the supporting line dominates the squared change in the positive part. -/
lemma hinge_support (u v : ℝ) :
    (max v 0 - max u 0) ^ 2 ≤ hinge v - hinge u - 2 * (v - u) * max u 0 := by
  unfold hinge
  rcases le_total u 0 with hu | hu
  · simp [max_eq_right hu]
  · rw [max_eq_left hu]
    linear_combination 2 * u * le_max_left v 0

lemma hinge_taylor (x c : ℝ) :
    |hinge (x+c) - hinge x - 2*c*max x 0| ≤ c^2 := by
  have nonneg : 0 ≤ hinge (x + c) - hinge x - 2 * c * max x 0 := by
    simpa only [add_sub_cancel_left] using (sq_nonneg _).trans (hinge_support x (x + c))
  rw [abs_of_nonneg nonneg]
  -- Reverse the endpoints and complete the square for the upper bound.
  linear_combination hinge_support (x + c) x + sq_nonneg (max (x + c) 0 - max x 0 - c)

/-- Functions with a common supporting slope at each point have equal increments. -/
lemma sub_eq_of_support {F G m : ℝ → ℝ}
    (hf : ∀ s t, (t - s) * m s ≤ F t - F s)
    (hg : ∀ s t, (t - s) * m s ≤ G t - G s)
    {a b : ℝ} (hab : a ≤ b) : F b - F a = G b - G a := by
  -- The slope at each end bounds the error by the length times the rise in slope.
  have le {f g : ℝ → ℝ} (p : ∀ s t, (t - s) * m s ≤ f t - f s)
      (q : ∀ s t, (t - s) * m s ≤ g t - g s) : g b - g a ≤ f b - f a := by
    have h := OAI.NumberTheory.BSD.RADCOM.le_of_drop_bound
      (fun x => f x - g x) (fun x => -m x) hab (by
        intro s t _ _ _
        linear_combination p s t + q t s)
    linarith only [h]
  exact le_antisymm (le hg hf) (le hf hg)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {a : ℝ}
lemma HasMean.scale (h : HasMean μ f a) (c : ℝ) :
    HasMean μ (fun x => c * f x) (c*a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul,h.val]⟩

/-- Integrate supporting slopes first. Only the increments of F need to be integrable. -/
lemma hasMean_increments {F M : ℝ → X → ℝ} {Q m : ℝ → ℝ}
    (meas : ∀ s, Measurable (F s))
    (support : ∀ s t x, (t - s) * M s x ≤ F t x - F s x)
    (mean : ∀ s, HasMean μ (M s) (m s))
    (bound : ∀ s t, (t - s) * m s ≤ Q t - Q s)
    {a b : ℝ} (hab : a ≤ b) :
    HasMean μ (fun x => F b x - F a x) (Q b - Q a) := by
  -- Both endpoint slopes are integrable and trap the increment between them.
  have inc (s t) : Integrable (fun x => F t x - F s x) μ := by
    refine integrable_of_le_of_le ((meas t).sub (meas s)).aestronglyMeasurable
      (.of_forall (support s t)) (.of_forall fun x => ?_)
      ((mean s).scale (t - s)).integrable ((mean t).scale (t - s)).integrable
    linear_combination support t s x
  let I t := ∫ x, F t x - F a x ∂μ
  have slope (s t) : (t - s) * m s ≤ I t - I s := by
    unfold I
    rw [← integral_sub (inc a t) (inc a s), ← ((mean s).scale (t - s)).val]
    simp only [sub_sub_sub_cancel_right]
    exact integral_mono ((mean s).scale (t - s)).integrable (inc s t) (support s t)
  refine ⟨inc a b, ?_⟩
  simpa [I] using sub_eq_of_support slope bound hab

end

namespace Plane
variable {P : Type*} [Lattice P] [Zero P] [Kit P] (A : Plane P) {f g : Label}

lemma mean_hinge (h : PL f) (k : PL g) :
    HasMean A.law (fun z => hinge (f z - g z)) (D (A.render f ⊔ A.render g) (A.render g)) := by
  let F t z := hinge (f z - g z + t)
  let Q t := D (shift (A.render f) t ⊔ A.render g) (A.render g)
  have meas (t) : Measurable (F t) :=
    (((h.sub k).add (PL.const t)).sup (PL.const 0)).cont.measurable.pow_const _
  have slope (s : ℝ) :
      HasMean A.law (fun z => 2 * max (f z - g z + s) 0)
        (2 * (tr (shift (A.render f) s ⊔ A.render g) - tr (A.render g))) := by
    have hs := h.add (PL.const s)
    have m := ((A.mean (hs.sup k)).sub (A.mean k)).scale 2
    rw [A.render_sup hs k, A.render_shift h] at m
    simpa only [← max_sub_sub_right, sub_self, sub_add_eq_add_sub] using m
  have inc (n : ℕ) : HasMean A.law (fun z => F 0 z - F (-n) z) (Q 0 - Q (-n)) := by
    refine hasMean_increments meas ?_ slope (D_support _ _) (by simp)
    intro s t z
    unfold F
    have gap := hinge_support (f z - g z + s) (f z - g z + t)
    linear_combination gap + sq_nonneg (max (f z - g z + t) 0 - max (f z - g z + s) 0)

  suffices HasMean A.law (F 0) (Q 0) by simpa [F,Q]
  refine HasMean.monotone_limit inc ?_ ?_ (meas _) ?_ ?_
  · intro n z
    exact sub_nonneg.mpr (hinge_mono (by simp))
  · intro i j hij z
    exact sub_le_sub_left (hinge_mono (add_le_add le_rfl (neg_le_neg (Nat.cast_le.mpr hij)))) _
  · intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f z - g z))]
      with n hn
    have e : F (-n) z = 0 := by
      unfold F hinge
      rw [← sub_eq_add_neg,max_eq_right (sub_nonpos.mpr hn)]
      norm_num
    rw [e, sub_zero]
  · have L := (tail_limit (A.render f) (A.render g)).const_sub (Q 0)
    rwa [sub_zero] at L

theorem distance (h : PL f) (k : PL g)
    : HasMean A.law (fun z => (f z - g z) ^ 2) (D (A.render f) (A.render g)) := by
  have p := (A.mean_hinge h k).add (A.mean_hinge k h)
  simp only [hinge_split] at p
  rw [sup_comm (A.render g), D_sym _ (A.render f), add_comm, D_top] at p
  exact p

lemma square (h : PL f) :
    HasMean A.law (fun z => (f z)^2) (D (A.render f) 0) := by
  simpa using A.distance h (PL.const 0)

lemma product (h : PL f) (k : PL g) :
    HasMean A.law (fun z => f z * g z) (pair (A.render f) (A.render g)) := by
  convert ((((A.square h).add (A.square k)).sub (A.distance h k)).scale (1/2)) using 1
  · funext z; ring
  · unfold pair; ring

end Plane
end OAI.NumberTheory.RankCircuits.Velo
