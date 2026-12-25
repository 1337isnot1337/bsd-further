/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Law
import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Cold
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Reset
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Dini
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Lift
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Freeze

Locate on the return arc a point with strong slope, then apply
clear return at its scalar offset.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10
namespace Stage

private lemma exists_slope {w g : ℝ → ℝ} {τ c : ℝ} (ht : 0 < τ)
    (hw : ContinuousOn w (Set.Icc 0 τ))
    (h : ∀ z ∈ Set.Icc 0 τ,
      HasDerivWithinAt (fun r => w (z+r)) (g z) (Set.Ici 0) 0)
    (hsec : w 0 < w τ - τ*c) :
    ∃ z ∈ Set.Icc 0 τ, c ≤ g z := by
  by_contra! hg
  linarith [Walk.Upper.segment ht.le hw fun z hz =>
    (Walk.Upper.of_deriv (h z (Set.Ico_subset_Icc_self hz))).mono
      (hg z (Set.Ico_subset_Icc_self hz)).le]

variable {s : Kit} [s.Law] {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}

private lemma reset_strong {S : Stage s Ω a} {z : ℝ} (hz : 0 ≤ z)
    {V Q} (h : S.Strong (z • 1) V Q) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V' : T.Tpl),
      T.Strong 0 V' Q ∧ V' ≤ e.lift V ∧ T.ρ 0 V' = S.ρ (z • 1) V := by
  rcases hz.eq_or_lt with rfl|hz
  · rw [zero_smul] at *
    exact ⟨_, .refl S, V, h, (Ext.refl_lift ..).ge, rfl⟩
  obtain ⟨d,hd⟩ := S.exists_clear S.B_color (HMat.posDef_one.smul hz)
  refine ⟨_, d.extn, _, hd.strong d.G.zero_mem_dom (by simpa using h), d.descend_le V, ?_⟩
  rw [hd.ρ_pos d.G.zero_mem_dom, add_zero]

private lemma Frost.freeze {S : Stage s Ω a} (f : S.Frost) (U : S.Tpl)
    {L δ : ℝ} (ht : f.t * L < f.τ * (L+δ))
    (h : -f.t * L ≤ S.ρ (f.t • 1) U - S.ρ 0 U) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl) (Q : HMat D),
      T.Strong 0 V Q ∧ -L - δ ≤ Q.tr ∧ T.dist 0 V (e.lift U) ≤ f.t * L := by
  obtain ⟨Q,hQ⟩ := f.strong_deriv U
  let w (z : ℝ) := f.w U (z • 1)
  have hm {z} (hz : z ∈ Set.Icc 0 f.τ) : z • 1 ∈ f.arc :=
    f.smul_mem_arc hz.1 (hz.2.trans_lt f.τ_lt)
  have hw : ContinuousOn w (Set.Icc 0 f.τ) := fun z hz =>
    ((f.continuous_w U (hm hz)).comp (f := fun z : ℝ => z • 1) (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  have hd (z) (hz : z ∈ Set.Icc 0 f.τ) :
      HasDerivWithinAt (fun r => w (z+r)) (Q (z • 1)).tr (Set.Ici 0) 0 := by
    simpa [w, add_smul] using (hQ _ (hm hz)).2 1 HMat.posDef_one.nonneg
  have hs : w 0 < w f.τ - f.τ*(-L-δ) := by
    unfold w
    rw [f.w_target, zero_smul]
    have he : f.w U 0 ≤ S.ρ 0 U := by
      rw [← f.d.extn.ρ_lift f.d.T.zero_mem_dom U]
      exact f.d.T.ρ_mono f.d.T.zero_mem_dom (f.d.descend_le U)
    linarith
  obtain ⟨z,hz,hz'⟩ := exists_slope (g := fun z => (Q (z • 1)).tr) f.τ_pos hw hd hs
  obtain ⟨T,e,V,hV,hb,hr⟩ := reset_strong hz.1 (hQ _ (hm hz)).1
  refine ⟨T,f.d.extn.trans e,V,_,hV,hz',?_⟩
  have le : V ≤ (f.d.extn.trans e).lift U := by
    rw [f.d.extn.trans_lift]
    exact hb.trans (e.lift_mono (f.d.descend_le U))
  rw [T.dist_of_le _ le, (f.d.extn.trans e).ρ_lift T.zero_mem_dom, hr]
  have v : S.ρ (f.t • 1) U ≤ f.d.T.ρ (z • 1) (f.d.descend U) := by
    rw [← f.w_target U]
    exact f.d.T.antitoneOn_ρ _ (hm hz).1 f.τ_mem.1
      (smul_le_smul_of_nonneg_right hz.2 HMat.posDef_one.nonneg)
  linarith

open Filter Topology

/-- Freeze a finite secant to reach a strong degree bound. -/
public theorem freeze [Finite C] [Nonempty D] (S : Stage s Ω a) (U : S.Tpl)
    {t L δ : ℝ} (ht : 0 < t) (h : -t * L ≤ S.ρ (t • 1) U - S.ρ 0 U) (hδ : 0 < δ) :
    ∃ (T : Stage s Ω a) (e : S.Ext T) (V : T.Tpl) (Q : HMat D),
      T.Strong 0 V Q ∧ -L - δ ≤ Q.tr ∧ T.dist 0 V (e.lift U) ≤ t * L := by
  have w : t * L < t * (L + δ) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hδ) ht
  have he : ∀ᶠ τ in 𝓝[<] t, t * L < τ * (L+δ) :=
    ((continuous_id.mul continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
      |>.eventually (lt_mem_nhds w)
  obtain ⟨τ, h1, h2, h3⟩ :=
    (he.and (eventually_mem_nhdsWithin.and ((lt_mem_nhds ht).filter_mono
      nhdsWithin_le_nhds))).exists
  obtain ⟨f, rfl, rfl⟩ := Frost.exists_data S h3 h2
  exact f.freeze U h1 h

end Stage

end OAI.NumberTheory.BSD.RADCOM.C10
