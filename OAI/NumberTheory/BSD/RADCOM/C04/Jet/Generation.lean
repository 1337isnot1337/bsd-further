/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.AR.Generation
import OAI.NumberTheory.BSD.RADCOM.Subdivision
import OAI.NumberTheory.HeckeWeil.AR.Ind
import OAI.NumberTheory.HeckeWeil.AR.Height

/-!
# Dual generation and comparison of specialized flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

/-- Counterpart of `OAI.NumberTheory.HeckeWeil.AR.right_bound` with the increment bounded above. -/
lemma left_bound (f g : ℝ → ℝ) (hf : Antitone f) {T : ℝ} (hT : 0 ≤ T)
    (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → g b - g a ≤ (b - a) * f a) :
    g T - g 0 ≤ ∫ t in (0 : ℝ)..T, f t := by
  have hc := right_bound (fun t => - f (T - t)) (fun t => g (T - t))
    (fun _ _ h => neg_le_neg (hf (sub_le_sub_left h T))) hT (by
      intro a b ha hab hb
      have e := inc (T - b) (T - a) (sub_nonneg.mpr hb) (sub_le_sub_left hab _)
        (sub_le_self _ ha)
      rw [show T - a - (T - b) = b - a by ring] at e
      simpa [mul_neg] using neg_le_neg e)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left, sub_zero, sub_self] at hc
  simpa using neg_le_neg hc

variable {X Y : Type*} [Flags X] [WBT Y] {T : ℝ} {f g : X}

/-- Length upper bound by specialized suffixes. -/
lemma suffix_len {S : Obj X → ℝ → Y} (s : IsSpec S) (hT : 0 ≤ T)
    (hf : InCap 0 T f) {y : Y} (hy : InCap 0 T y)
    (hub : ∀ t, 0 ≤ t → t ≤ T → y ≤ shift (S (cut f t) (T - t)) t) :
    len y ≤ len f := by
  rw [len_capped hT hf]
  have endl : len (y ⊓ anchor T) - len (y ⊓ anchor 0) = len y := by
    rw [inf_eq_left.mpr hy.2, inf_eq_right.mpr hy.1]
    simp
  rw [← endl]
  refine left_bound _ (fun t => len (y ⊓ anchor t)) (fun _ _ h =>
    len_mono (antitone_cut f h)) hT ?_
  intro a b ha hab hb
  have i : y ⊓ anchor b ≤ shift (S (cut f a) (b - a)) a := by
    refine (inf_le_inf_right _ (hub a ha (hab.trans hb))).trans ?_
    rw [show anchor b = shift (anchor (b - a) : Y) a by rw [shift_anchor, sub_add_cancel],
      ← shift_inf, s.inf_anchor _ (sub_nonneg.mpr hab) (sub_le_sub_right hb _)]
  calc
    len (y ⊓ anchor b) - len (y ⊓ anchor a) = gap (y ⊓ anchor b) (anchor a) := by
      rw [gap_eq, inf_assoc, inf_eq_right.mpr (anchor_mono hab)]
    _ ≤ gap (shift (S (cut f a) (b - a)) a) (anchor a) := gap_mono_left i _
    _ = (b - a) * len (cut f a) := by
      rw [← shift_origin, gap_shift, gap_of_ge (s.nonneg ..), s.len _ (sub_nonneg.mpr hab)]
      simp

variable {R : X → Y}

lemma specialize_le (m : Monotone R) (s : IsSpec (specialize R))
    (l : ∀ x, len (R x) = len x)
    (hT : 0 ≤ T) (hf : InCap 0 T f) (hg : InCap 0 T g)
    (cmp : ∀ a b, 0 < a → a < b → b ≤ T →
      specialize R (cut f b) (b - a) ≤ specialize R (cut g a) (b - a)) :
    R f ≤ R g := by
  have cf := specialize_cap m s hT hf
  have cg := specialize_cap m s hT hg
  have cp : InCap 0 T (R f ⊔ R g) :=
    ⟨cf.1.trans le_sup_left, sup_le cf.2 cg.2⟩
  apply sup_eq_right.mp
  symm
  apply cg.capped.tight.eq_of_len cp.capped.tight le_sup_right
  rw [l g]
  refine suffix_len s hT hg cp ?_
  intro a ha hT'
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [hg.cut_top (show (0:ℝ) ≤ 0 from le_rfl), s.top hT] using cp.2
  have aux (x : X) (hx : InCap 0 T x)
      (h : ∀ b, a < b → b ≤ T →
        specialize R (cut x b) (b - a) ≤ specialize R (cut g a) (b - a)) :
      R x ≤ shift (specialize R (cut g a) (T - a)) a := by
    apply (generation m s hT hx (l x).le).2
    rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
    rcases lt_or_ge a b with hab | hab
    · apply (le_sup_left (b := anchor a)).trans
      rw [s.sup_anchor _ ha hab.le, shift_le_shift_iff]
      exact (h b hab hb').trans (s.mono_time _ (sub_le_sub_right hb' _))
    · refine (s.cap _ hb).2.trans ((anchor_mono hab).trans ?_)
      rw [← shift_origin, shift_le_shift_iff]
      exact s.nonneg ..
  exact sup_le (aux f hf (fun b hab hb => cmp a b ha' hab hb))
    (aux g hg (fun _ hab _ => s.mono (antitone_cut g hab.le) _))

/-! ## Generation as a closed additive cone -/

/-- Split the flag capped at b into its part below a and the remaining layer,
translated up by a. -/
private lemma split_layer (f : X) {a b : ℝ} (hab : a ≤ b) :
    shift (f ⊓ anchor b) a =
      cadd (f ⊓ anchor a) ((f ⊓ anchor b) ⊔ anchor a) := by
  rw [← cadd_anchor, ← cadd_sort, inf_assoc, inf_eq_right.mpr (anchor_mono hab)]

/-- On a step of width at most δ, the indicator at the right endpoint
covers the layer of the flag shifted down by δ. -/
private lemma cover_layer (f : X) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (step : b - a ≤ δ) :
    (shift f (-δ) ⊓ anchor b) ⊔ anchor a ≤ shift (dil (b - a) (ind (cut f b))) a := by
  rw [← dil_ind_sup _ ha hab]
  refine sup_le (le_iff_cut.mpr fun t => ?_) le_sup_right
  rcases le_or_gt t a with ht | ht
  · exact le_top.trans (anchor_le_iff.mp ((anchor_mono ht).trans le_sup_right)).ge
  refine le_trans ?_ (cut_mono le_sup_left t)
  rw [cut_dil_ind, ite_eq_right (ha.trans_lt ht).not_ge]
  split
  · -- Above a, the shifted cut at t comes from level t + δ ≥ b.
    refine (cut_mono inf_le_left t).trans ?_
    rw [cut_shift]
    exact antitone_cut f (by linarith)
  · exact (le_anchor_iff.mp inf_le_right t (not_le.mp ‹¬ t ≤ b›)).le

/-- Suppose `f` lies between the anchors at 0 and T. A closed set containing
zero and closed under cone addition contains `f` if it contains all nonnegative
dilations of the cut indicators for `0 < b ≤ T`. -/
lemma cone_generation (G : Set X) (hG : IsClosed G)
    (zero : (0:X) ∈ G)
    (add : ∀ x ∈ G, ∀ y ∈ G, cadd x y ∈ G)
    (hT : 0 ≤ T) (hf : InCap 0 T f)
    (h : ∀ b, 0 < b → b ≤ T → ∀ t : ℝ, 0 ≤ t → dil t (ind (cut f b)) ∈ G) :
    f ∈ G := by
  apply hG.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (Real.sqrt (rate X))
  -- At each endpoint, the sum of the layers stays between the two capped flags.
  let P (a : ℝ) := ∃ x ∈ G, shift f (-δ) ⊓ anchor a ≤ x ∧ x ≤ f ⊓ anchor a
  suffices P T by
    obtain ⟨x, hx, lo, hi⟩ := this
    rw [inf_eq_left.mpr ((shift_le f (neg_nonpos.mpr hδ.le)).trans hf.2)] at lo
    refine ⟨x, hx, ?_⟩
    rw [dist_comm]
    apply (dist_mono_right lo (hi.trans inf_le_left)).trans_lt
    rwa [dist_to_shift, abs_neg, abs_of_pos hδ]
  have base : 0 ≤ f := by simpa using hf.1
  refine Subdivision.advance (P := P) hδ hT ?_ ?_
  · refine ⟨0, zero, ?_, ?_⟩
    · rw [anchor_zero]
      exact inf_le_right
    · rw [anchor_zero]
      exact le_inf base le_rfl
  rintro a b ha hab hb step ⟨x, hx, lo, hi⟩
  have hb0 := ha.trans_lt hab
  refine ⟨_, add x hx _ (h b hb0 hb _ (sub_nonneg.mpr hab.le)), ?_, ?_⟩
  · rw [← shift_le_shift_iff (s := a), split_layer _ hab.le, ← cadd_shift_right]
    exact cadd_mono lo (cover_layer f ha hab.le step)
  · rw [← shift_le_shift_iff (s := a), split_layer f hab.le, ← cadd_shift_right,
      ← dil_ind_sup _ ha hab.le]
    apply cadd_mono hi
    refine sup_le_sup (le_inf ((dil_ind_le hb0 base).mpr le_rfl) ?_) le_rfl
    simpa using ((inCap_ind (cut f b)).dil hb0.le).2

/-- Per-length upper bound on costs of positive levels extends to flag. -/
lemma cone_cost_le {g : X → WithTop ℝ} (hg : ConeCost g)
    (hT : 0 ≤ T) (hf : InCap 0 T f) (B : ℝ)
    (h : ∀ t, 0 < t → t ≤ T →
      g (ind (cut f t)) ≤ ↑(len (cut f t) * B : ℝ)) :
    g f ≤ ↑(len f * B : ℝ) := by
  apply cone_generation {x | g x ≤ ↑(len x * B : ℝ)} _ _ _ hT hf
  · intro b hb hbT t ht
    simp only [Set.mem_ofPred_eq, hg.homog ht, len_dil ht, len_ind]
    rw [mul_assoc, WithTop.coe_mul]
    exact WT.mul_le ht (h b hb hbT)
  · exact hg.lsc.isClosed_epigraph.preimage
      (continuous_id.prodMk (WithTop.continuous_coe.comp (continuous_len.mul continuous_const)))
  · simp [hg.zero]
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq, len_cadd]
    rw [add_mul, WithTop.coe_add]
    exact (hg.cadd x y).trans (add_le_add hx hy)

lemma height_le {ι : Type*} {ν : ι → ℝ} (A : Arith ν) {f : A.X}
    (hT : 0 ≤ T) (hf : InCap 0 T f) (B : ℝ)
    (h : ∀ t, 0 < t → t ≤ T → A.ht (cut f t) ≤ ↑(len (cut f t) * B : ℝ)) :
    A.h f ≤ ↑(len f * B : ℝ) :=
  cone_cost_le A.arith.toGoodHeight.coneCost hT hf B h

end OAI.NumberTheory.BSD.RADCOM.Jet
