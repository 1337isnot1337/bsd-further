/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Cut
public import OAI.NumberTheory.HeckeWeil.AR.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Generation by specialized levels

For a nonnegative bounded flag, its image is the join of its cuts
specialized up to their respective levels. Just use monotonicity
for one direction. Conversely, this join has to realize at least
the layer integral giving length of the flag: compare the increments
of length below a moving anchor with those on a single specialized
cut (`generation_len`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory

/--
Elementary monotone integration bound by a potential whose increments dominate
the right-endpoint sums.
-/
theorem right_bound
    (f g : ℝ → ℝ) (hf : Antitone f)
    {T : ℝ} (hT : 0 ≤ T) (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → (b - a) * f b ≤ g b - g a)
    : (∫ t in (0 : ℝ)..T, f t) ≤ g T - g 0 := by
  -- Each bisection halves the error bound: the two drops of f telescope.
  have bound (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      (∫ t in a..b, f t) - (g b - g a) ≤ (1/2 : ℝ)^n * ((b-a) * (f a - f b)) := by
    induction n generalizing a b with
    | zero =>
      have h := intervalIntegral.integral_mono_on hab hf.intervalIntegrable
        (intervalIntegrable_const (c := f a)) (fun x hx => hf hx.1) (μ := volume)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      rw [pow_zero]
      linarith [inc a b ha hab hb]
    | succ n ih =>
      have l : a ≤ (a+b)/2 := by linarith
      have r : (a+b)/2 ≤ b := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := (a+b)/2)
        hf.intervalIntegrable hf.intervalIntegrable, pow_succ]
      linear_combination ih a _ ha l (r.trans hb) + ih _ b (ha.trans l) r hb
  have h := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const _)
    (fun n => bound n 0 T le_rfl hT le_rfl)
  simpa using h

variable {X Y : Type*} [Flags X] [WBT Y] {R : X → Y} {x : X} {T : ℝ}

theorem len_capped (hT : 0 ≤ T) (hx : InCap 0 T x) : len x = ∫ t in (0 : ℝ)..T, len (cut x t) := by
  rw [len_eq_cut, intervalIntegral.integral_of_le hT,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 T)]
  · exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp [tailLen, ht.1.not_ge])
  · intro t ht
    rcases le_or_gt t 0 with h | h
    · simp [tailLen, h, hx.cut_top h]
    · simp [tailLen, h.not_ge, hx.cut_bot (lt_of_not_ge fun le => ht ⟨h, le⟩)]

theorem generation_len
    {S : Obj X → ℝ → Y} (h : IsSpec S)
    (hT : 0 ≤ T) (hx : InCap 0 T x)
    {y : Y} (hub : ∀ t, 0 ≤ t → t ≤ T → S (cut x t) t ≤ y)
    : len x ≤ len y := by
  have hy : 0 ≤ y := (h.nonneg _ _).trans (hub 0 le_rfl hT)
  rw [len_capped hT hx]
  refine (right_bound _
    (fun t => len (y ⊓ anchor t))
    (fun _ _ le => len_mono (antitone_cut x le))
    hT ?_).trans ?_
  · intro a b ha ab hb
    have h0 := ha.trans ab
    have step := gap_mono_left (le_inf (hub b h0 hb) (h.cap _ h0).2) (anchor a)
    rw [gap_eq, gap_eq, h.inf_anchor _ ha ab, h.len _ h0, h.len _ ha, ← sub_mul, inf_assoc,
        inf_eq_right.mpr (anchor_mono ab)]
      at step
    exact step
  · simpa [inf_eq_right.mpr hy] using len_mono (show y ⊓ anchor T ≤ y from inf_le_left)

theorem specialize_anchor (s : IsSpec (specialize R)) (hT : 0 ≤ T) : R (anchor T) = anchor T := by
  have := s.top hT
  rwa [specialize, ind_top, dil_anchor hT, mul_one] at this

theorem specialize_cap (m : Monotone R) (s : IsSpec (specialize R)) (hT : 0 ≤ T) (hx : InCap 0 T x)
    : InCap 0 T (R x) :=
  ⟨(specialize_anchor s le_rfl).ge.trans (m hx.1), (m hx.2).trans_eq (specialize_anchor s hT)⟩

theorem generation
    (m : Monotone R) (s : IsSpec (specialize R)) (hT : 0 ≤ T) (hx : InCap 0 T x)
    (l : len (R x) ≤ len x)
    : IsLUB ((fun t => specialize R (cut x t) t) '' Set.Icc 0 T) (R x) := by
  have hx0 : 0 ≤ x := by simpa using hx.1
  have hub (t : ℝ) : specialize R (cut x t) t ≤ R x := by
    refine m ?_
    rcases le_or_gt t 0 with h | h
    · rw [dil_nonpos h]; exact hx0
    · exact (dil_ind_le h hx0).mpr le_rfl
  have hR := specialize_cap m s hT hx
  constructor
  · rintro _ ⟨t, _, rfl⟩; exact hub t
  intro z hz
  have H (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) : specialize R (cut x t) t ≤ R x ⊓ z :=
    le_inf (hub t) (hz (Set.mem_image_of_mem _ ⟨ht, ht'⟩))
  have hi : InCap 0 T (R x ⊓ z) :=
    ⟨(s.cap _ le_rfl).1.trans (H _ le_rfl hT), inf_le_left.trans hR.2⟩
  exact inf_eq_left.mp (hi.capped.tight.eq_of_len hR.capped.tight inf_le_left
    (l.trans (generation_len s hT hx H)))

end OAI.NumberTheory.HeckeWeil.AR
