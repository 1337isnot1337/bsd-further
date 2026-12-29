/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawTopology

/-!
# Score law of a flag as a slope law

`flagLaw`. Its calls are variational pairings against indicators,
maximized at the corresponding cuts. Estimates and continuity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter

variable {L : Type*} [RankLat L] (x y : F L) (t : ℝ)

def flagLaw : SLaw := .mk (displ 0 x) (displ_int ..)

namespace flagLaw

lemma μ : (flagLaw x).μ = displ 0 x := rfl

lemma mass : (flagLaw x).mass = total L := (displ_mass ..).trans (rate_F L)

lemma moment : (flagLaw x).moment = len x := by
  simpa [SLaw.moment, μ, len_zero] using displ_mean 0 x

lemma Ici : (flagLaw x).μ.real (Set.Ici t) = len (cut x t) := tail_displ x t

lemma square : (flagLaw x).Square := displ_sq ..

lemma ms : (flagLaw x).ms = size x ^ 2 :=
  tight_iff_second.mp (bt_tight x)

lemma call_eq : (flagLaw x).call t = call 0 x t := displ_call ..

lemma call_dist : |(flagLaw x).call t - (flagLaw y).call t| ≤ d1 x y := by
  simpa [call_eq] using call_distance 0 x 0 y t

variable {x y}
variable {S : Set (F L)} {m : Measure (F L → ℝ)}

lemma map (h : ScoreLaw S m) (hx : x ∈ S) : m.map (fun ω => ω x) = (flagLaw x).μ := by
  simpa [μ] using h.map_eval hx

lemma integral (h : ScoreLaw S m) (hx : x ∈ S) {f : ℝ → ℝ}
    (hi : Integrable f (flagLaw x).μ) :
    Integrable (fun ω => f (ω x)) m ∧
    ∫ ω, f (ω x) ∂m = ∫ t, f t ∂(flagLaw x).μ := by
  rw [← map h hx] at hi ⊢
  exact ⟨hi.comp_aemeasurable (measurable_pi_apply x).aemeasurable, (integral_map (measurable_pi_apply x).aemeasurable
    hi.aestronglyMeasurable).symm⟩

private lemma pair_integral (h : ScoreLaw S m) (hx : x ∈ S)
    {U : L} (hu : indic U ∈ S) :
    Integrable (fun ω => ω x * ω (indic U) - t * ω (indic U)) m ∧
    ∫ ω, ω x * ω (indic U) - t * ω (indic U) ∂m = pair x (indic U) - t * len U := by
  have hi := h.integrable_mul hx hu
  have hj := (h.integrable hu).const_mul t
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_const_mul, h.integral_mul hx hu, h.integral hu,
    len_ind, one_mul, one_mul]

variable (x y)

lemma le_call (U : L) : pair x (indic U) - t * len U ≤ (flagLaw x).call t := by
  obtain ⟨S, hS, hx, hu⟩ := exists_maxFlat_pair x (indic U)
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := pair_integral t h hx hu
  obtain ⟨hj, hj'⟩ := integral h hx ((flagLaw x).call_int t)
  rw [SLaw.call, ← hj', ← hi']
  refine integral_mono_ae hi hj ?_
  filter_upwards [h.ae_ind hu] with ω hω
  rcases hω with hω|hω <;> simp [hω]

lemma call_cut : pair x (ind (cut x t)) - t * len (cut x t) = (flagLaw x).call t := by
  obtain ⟨S, hS, hx, hu⟩ := exists_maxFlat_pair x (ind (cut x t))
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := pair_integral t h hx hu
  obtain ⟨hj, hj'⟩ := integral h hx ((flagLaw x).call_int t)
  rw [SLaw.call, ← hj', ← hi']
  refine integral_congr_ae ?_
  filter_upwards [h.seen_cut hx t, h.ae_ind hu] with ω hc hω
  have hcut : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := Iff.of_eq hc
  rcases hω with hω | hω <;> simp [hω] at hcut ⊢ <;> linarith

private lemma fee_sq_le (x y r : ℝ) :
    (max (|x|-r) 0)^2/2 ≤ 2 * ((max (|y|-r) 0)^2/2) + (x-y)^2 := by
  have h : max (|x|-r) 0 ≤ max (|y|-r) 0 + |x-y| :=
    max_le (by linarith [abs_sub_abs_le_abs_sub x y, le_max_left (|y|-r) 0]) (by positivity)
  nlinarith [sq_nonneg (max (|y|-r) 0 - |x-y|), sq_abs (x-y),
    pow_le_pow_left₀ (le_max_right _ _) h 2]

lemma tailReal_dist {r : ℝ} (hr : 0 ≤ r) :
    (flagLaw x).tailReal r ≤ 2 * (flagLaw y).tailReal r + dist x y ^ 2 := by
  obtain ⟨S, hS, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨m, h⟩ := hS.scores
  obtain ⟨hi, hi'⟩ := integral h hx ((square x).tailReal_int hr)
  obtain ⟨hj, hj'⟩ := integral h hy ((square y).tailReal_int hr)
  have hd := h.second hy hx
  rw [one_mul, dist_comm] at hd
  have hk : Integrable (fun ω => (ω x - ω y)^2) m := ((h.lp hx).sub (h.lp hy)).integrable_sq
  rw [← hd, SLaw.tailReal_eq _ hr, SLaw.tailReal_eq _ hr, ← hi', ← hj',
    ← integral_const_mul, ← integral_add (hj.const_mul 2) hk]
  exact integral_mono hi ((hj.const_mul _).add hk) (fun _ => fee_sq_le ..)

end flagLaw

end OAI.NumberTheory.BSD.RADCOM
