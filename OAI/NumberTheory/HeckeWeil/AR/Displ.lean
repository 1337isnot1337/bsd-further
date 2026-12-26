/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.StrikeExist
public import OAI.NumberTheory.HeckeWeil.AR.Escape

/-!
# Displacement laws

The call properties, including tail decay as shown in `Escape`, give a `PricePair`
and thus a law, unique by strikes. Second moment conclusions by the area results
of `Strike` and `Escape`; the other formulas follow from call calculations
(e.g., for meet/join, the two gap formulas give strike transforms of min/max).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory

variable {X : Type*} [WBT X]

lemma call_convex (x y : X) : ConvexOn ℝ univ (call x y) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ a b ha hb he
  have h := call_chord_le x x y y ⟨b, hb, by linarith⟩ s t
  rw [chord_same, chord_same] at h
  rw [show a = 1 - b by linarith]
  exact h

lemma pricePair (x y : X) :
    PricePair (call x y) (call y x) (rate X) (len y - len x) where
  rate := rate_nonneg
  call_nonneg := call_nonneg x y
  put_nonneg := call_nonneg y x
  anti_call := antitone_call ..
  anti_put := antitone_call ..
  parity := call_sub_rev x y
  cont := call_cont ..
  convex := call_convex ..
  call_tail := tendsto_call_tail ..
  put_tail := tendsto_call_tail ..

lemma displ_eq_law (x y : X) : displ x y = PricePair.law (call x y) (rate X) := by
  have h := pricePair x y
  obtain ⟨_, hi, hs⟩ : IsFiniteMeasure (displ x y) ∧
      Integrable (fun t => t) (displ x y) ∧ ∀ s, call x y s = strike (displ x y) s :=
    Classical.epsilon_spec (p := fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s)
      ⟨_, inferInstance, h.int, fun s => (h.call s).symm⟩
  exact Strike.ext hi h.int fun s => by rw [h.call, hs]

section
variable (x y : X)

instance displ_finite : IsFiniteMeasure (displ x y) := by rw [displ_eq_law]; infer_instance

lemma displ_mass : (displ x y).real univ = rate X := by
  rw [displ_eq_law]; exact (pricePair x y).mass

lemma displ_int : Integrable (fun t => t) (displ x y) := by
  rw [displ_eq_law]; exact (pricePair x y).int

lemma displ_call (s : ℝ) : strike (displ x y) s = call x y s := by
  rw [displ_eq_law]; exact (pricePair x y).call s

private lemma put (s : ℝ) : strike (Strike.rev (displ x y)) s = call y x s := by
  rw [displ_eq_law]; exact (pricePair x y).put s

private lemma both : Strike.both (displ x y) = fun s => 2 * (call x y s + call y x s) := by
  ext
  rw [Strike.both, displ_call, put]

lemma displ_sq : Integrable (fun t => t ^ 2) (displ x y) := by
  rw [Strike.sq_integrable_iff (displ_int x y), both]
  exact ((integrableOn_call x y 0).integrable.add (integrableOn_call y x 0)).const_mul _

variable {x y} in
lemma displ_unique {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable (fun t => t) ν)
    (hc : ∀ s, call x y s = strike ν s) :
    displ x y = ν := Strike.ext (displ_int x y) hi fun s => by rw [displ_call, hc]

private lemma of_map {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hi : Integrable f μ)
    (hc : ∀ s, call x y s = ∫ t, max (f t - s) 0 ∂μ) :
    displ x y = μ.map f :=
  displ_unique (Strike.int_map hi) fun s => by
    rw [hc, strike, integral_map hi.aemeasurable (by fun_prop)]

lemma displ_self : displ x x = ENNReal.ofReal (rate X) • Measure.dirac 0 := by
  have : IsFiniteMeasure (ENNReal.ofReal (rate X) • Measure.dirac (0 : ℝ)) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  apply displ_unique
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · intro s
    rw [call_self, strike, integral_smul_measure, integral_dirac, zero_sub,
      ENNReal.toReal_ofReal rate_nonneg, smul_eq_mul]

lemma displ_shift_right (r : ℝ) : displ x (shift y r) = (displ x y).map (· + r) := by
  apply of_map
  · exact (displ_int x y).add (integrable_const _)
  · intro s
    rw [call_shift_right, ← displ_call, strike]
    congr 1
    ext t
    rw [show t - (s - r) = t + r - s by ring]

private lemma displ_scale {x' y' : X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, call x' y' (r * s) = r * call x y s)
    (h₀ : r = 0 → y' = x') :
    displ x' y' = (displ x y).map (r * ·) := by
  apply of_map
  · exact (displ_int x y).const_mul _
  · intro t
    rcases hr.eq_or_lt with rfl | hp
    · rw [h₀ rfl, call_self]
      simp only [zero_mul, zero_sub, integral_const, displ_mass, smul_eq_mul]
    rw [← mul_div_cancel₀ t hp.ne', h, ← displ_call, strike, ← integral_const_mul]
    congr 1
    ext s
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub]

lemma displ_sup (s : ℝ) : displ x (y ⊔ shift x s) = (displ x y).map (max s) := by
  apply of_map
  · exact (integrable_const s).sup (displ_int x y)
  · intro t
    have e : call x (y ⊔ shift x s) t =
        call x y (max s t) + rate X * (max s t - t) := by
      have he : shift x s ⊔ shift x t = shift x (max s t) :=
        ((monotone_shift x).map_sup s t).symm
      rw [call, gap_eq_sup, sup_assoc, he, call, gap_eq_sup, len_shift x t, len_shift x (max s t)]
      ring
    rw [e, ← displ_call, strike, ← displ_mass x y, ← smul_eq_mul, ← integral_const,
      ← integral_add (Strike.payoff (displ_int ..) _) (integrable_const _)]
    congr 1
    ext
    grind

lemma displ_inf (s : ℝ) : displ x (y ⊓ shift x s) = (displ x y).map (min s) := by
  apply of_map
  · exact (integrable_const s).inf (displ_int x y)
  · intro t
    have e : call x (y ⊓ shift x s) t = call x y (min s t) - call x y s := by
      have he : shift x s ⊓ shift x t = shift x (min s t) :=
        ((monotone_shift x).map_inf s t).symm
      rw [call, gap_eq, inf_assoc, he, call, gap_eq, call, gap_eq]
      ring
    rw [e, ← displ_call, ← displ_call, Strike.strike_sub (displ_int ..)]
    congr 1
    ext
    unfold Strike.spread
    grind

lemma displ_mean : (∫ t, t ∂displ x y) = len y - len x := by
  rw [displ_eq_law]; exact (pricePair x y).mean

lemma displ_abs : (∫ t, |t| ∂displ x y) = d1 x y := by
  rw [Strike.abs_moment (displ_int ..), put, displ_call, call_zero, call_zero, d1, add_comm]

lemma displ_area : (∫ t, t ^ 2 ∂displ x y) = area x y := by
  rw [Strike.sq_integral (displ_sq ..), both, integral_const_mul, area]

lemma displ_rev : (displ x y).map (fun t => -t) = displ y x :=
  (displ_unique (Strike.rev_int (displ_int ..)) (fun _ => (put ..).symm)).symm

lemma displ_chord (t : unitInterval) : displ x (chord x y t) = (displ x y).map ((t : ℝ) * ·) :=
  displ_scale x y t.2.1 (call_chord x y t) fun h => by
    rw [show t = 0 from Subtype.ext h]; simp

end

variable {x y : X}

lemma displ_le {s : ℝ} (h : y ≤ shift x s) : ∀ᵐ t ∂displ x y, t ≤ s :=
  (Strike.ae_le_iff (displ_int ..) _).mp ((displ_call ..).trans (gap_of_le h))

lemma area_eq (hx : Tight x) (hy : Tight y) : area x y = dist x y ^ 2 :=
  (area_eq_iff hx).mpr hy

lemma area_bt {B : Type*} [BT B] (x y : B) : area x y = dist x y ^ 2 :=
  area_eq (bt_tight _) (bt_tight _)

lemma displ_second (hx : Tight x) (hy : Tight y) :
    (∫ t, t ^ 2 ∂displ x y) = dist x y ^ 2 :=
  (displ_area ..).trans (area_eq hx hy)

lemma tight_iff_second :
    Tight x ↔ (∫ t, t ^ 2 ∂displ 0 x) = size x ^ 2 := by
  rw [displ_area, ← dist_origin_left, area_eq_iff tight_zero]

lemma displ_scale_dil {C : Type*} [WBTCone C] (x y : C) {s : ℝ} (hs : 0 ≤ s) :
    displ (dil s x) (dil s y) = (displ x y).map (s * ·) :=
  displ_scale x y hs (call_dil x y hs) fun h => by simp [h]

end OAI.NumberTheory.HeckeWeil.AR
