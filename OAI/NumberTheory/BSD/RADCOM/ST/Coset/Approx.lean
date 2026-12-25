/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Topology
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open Set Function MeasureTheory
open scoped ENNReal symmDiff

variable {G : QGroup}

section Measure

variable {X : Type*} [MeasurableSpace X]

/-- Profile intensity pushed to a factor. -/
def factorMeasure (i : Intensity G) (c : Z G → X) (P : Profile G) : Measure X :=
  (i.μ.restrict P.hypo).map (fun y => c y.1)

instance (i : Intensity G) (c : Z G → X) (P : Profile G)
    : IsFiniteMeasure (factorMeasure i c P) := by
  have : IsFiniteMeasure (i.μ.restrict P.hypo) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (i.finite P)⟩
  unfold factorMeasure
  infer_instance

lemma factor_real (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    (factorMeasure i c P).real A = i.m (P.piece (c ⁻¹' A)) := by
  have hm : Measurable (fun x : Z G × ℝ => c x.1) := hc.comp measurable_fst
  rw [factorMeasure, Measure.real, Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA), Intensity.m, Measure.real]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, Profile.mem_hypo, P.piece_apply (hc hA)]
  by_cases h : c x.1 ∈ A
  · simp [indicator, h]
  · simp [indicator, h]

lemma mass_two (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    i.m (P.piece (c ⁻¹' A)) + i.m (P.piece (c ⁻¹' Aᶜ)) = i.m P := by
  rw [← factor_real i hc P hA, ← factor_real i hc P hA.compl,
    measureReal_add_measureReal_compl hA, factor_real i hc P MeasurableSet.univ]
  congr 1
  ext x
  simp [P.piece_apply MeasurableSet.univ]

/-- The symmetric difference of the hypographs lies over the exceptional set
and below the common bound `V`. -/
lemma δ_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V : Profile G} (hp : P ≤ V) (hq : Q ≤ V) {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → P z = Q z) :
    i.δ P Q ≤ (factorMeasure i c V).real Fᶜ := by
  have hm : Measurable (fun x : Z G × ℝ => c x.1) := hc.comp measurable_fst
  rw [Intensity.δ, factorMeasure, map_measureReal_apply hm hF.compl,
    measureReal_restrict_apply (hm hF.compl)]
  refine measureReal_mono (subset_inter ?_ ?_)
    (measure_ne_top_of_subset inter_subset_right (i.finite V))
  · intro x hx hz
    have eq : x ∈ P.hypo ↔ x ∈ Q.hypo := by
      rw [Profile.mem_hypo, Profile.mem_hypo, he x.1 hz]
    exact (mem_symmDiff.mp hx).elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))
  · exact symmDiff_subset_union.trans (union_subset (Profile.hypo_mono hp) (Profile.hypo_mono hq))

lemma extra_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V W : Profile G} (hp : P ≤ V) (hq : Q ≤ W) (hvw : V ≤ W)
    {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → Q z ⊓ V z ≤ P z) :
    i.m (P ⊔ Q) - i.m P ≤ (factorMeasure i c V).real Fᶜ + (i.m W - i.m V) := by
  have h₁ : P ≤ (P ⊔ Q) ⊓ V := le_inf le_sup_left hp
  have h₂ : (P ⊔ Q) ⊔ V ≤ W := sup_le (sup_le (hp.trans hvw) hq) hvw
  have he' : i.δ P ((P ⊔ Q) ⊓ V) ≤ _ :=
    δ_on i hc hp inf_le_right hF (fun z hz =>
      le_antisymm (h₁ z) (by
        rw [Profile.inf_apply, Profile.sup_apply, inf_sup_right]
        exact sup_le inf_le_left (he z hz)))
  rw [i.δ_of_le h₁] at he'
  linarith [i.m_mono h₂, i.m_sup_add_m_inf (P ⊔ Q) V]

end Measure

lemma slab_excess {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    (P : Profile G) (z : Z G)
    {a b h w : ℝ} (hab : a ≤ b) (hw : w < (b-a) * h)
    (slab : ∀ y ∈ σ.support, (z/y).t ∈ Icc a b → P (z/y) = h) :
    w < ∫ y, P (z/y) ∂σ := by
  have hi : Integrable (fun y => P (z/y)) σ :=
    (P.pull (Homeomorph.divLeft z)).integrable' σ
  let S : Set (Z G) := Z.t ⁻¹' Icc (z.t-b) (z.t-a)
  have hm : MeasurableSet (S : Set (Z G)) := marginal.measurable measurableSet_Icc
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := S) hi
    (.of_forall fun y => P.nonneg _))
  have he : (fun y => P (z/y)) =ᵐ[σ.restrict S] fun _ => h := by
    filter_upwards [ae_restrict_of_ae Measure.support_mem_ae, ae_restrict_mem hm] with y hy hy'
    apply slab _ hy
    rw [Z.t_div]
    exact ⟨le_sub_comm.mpr hy'.2, sub_le_comm.mpr hy'.1⟩
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul,
    marginal.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_real_Icc, sub_sub_sub_cancel_left, max_eq_left (sub_nonneg.mpr hab)]
  exact hw

lemma profile_taper {K S : Set (Z G)} (hK : IsCompact K) (hS : IsOpen S)
    (sub : K ⊆ S) {h : ℝ} (hh : 0 ≤ h) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧ tsupport P ⊆ S ∧ ∀ z ∈ K, P z = h := by
  obtain ⟨b, h1, hc, hs, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hS sub
  let f : Z G → ℝ := fun z => h * b z
  have cont : Continuous f := continuous_const.mul b.continuous
  have bound (z) : f z ≤ h := mul_le_of_le_one_right hh (hr z).2
  have supp : support f ⊆ support b := fun z hz bz => hz (by simp [f, bz])
  let P : Profile G :=
    ⟨f, fun z => mul_nonneg hh (hr z).1, cont.measurable, Profile.bddAbove_of_le _ bound,
      HasCompactSupport.mono hc supp⟩
  exact ⟨P, cont, bound, (closure_mono supp).trans hs, fun z hz => by
    change h * b z = h
    rw [show b z = 1 from h1 hz, mul_one]⟩

/-- Choose the length first, then fit a closed interval of that length inside the band. -/
lemma inner_slab (B : Box) {h : ℝ} (hh : B.h < h) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ B.carrier ∧ B.mass < (b-a) * h := by
  have hp := B.h_nonneg.trans_lt hh
  have room : B.mass / h < B.ell := by
    rw [div_lt_iff₀ hp, mul_comm B.ell]
    exact mul_lt_mul_of_pos_right hh B.ell_pos
  obtain ⟨d, hd, hd'⟩ := exists_between room
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_sub_comm.mp hd')
  have hd0 := (div_nonneg B.mass_nonneg hp.le).trans hd.le
  refine ⟨a, a + d, le_add_of_nonneg_right hd0, Icc_subset_Ioo ha (lt_sub_iff_add_lt.mp ha'), ?_⟩
  rw [add_sub_cancel_left]
  exact (div_lt_iff₀ hp).mp hd

lemma excess_taper {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    {X : Type*} [TopologicalSpace X] {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    (B : Box) {h : ℝ} (hh : B.h < h)
    {J U : Set X} (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧
      (∀ z, P z ≠ 0 → z.t ∈ B.carrier ∧ c z ∈ U) ∧
      (∀ z, c z ∈ J → B.mass < ∫ y, P (z/y) ∂σ) := by
  obtain ⟨a, b, hab, hs, hw⟩ := inner_slab B hh
  have hK := (Z.isCompact_t (G := G) (isCompact_Icc (a := a) (b := b))).inter_right (hJ.preimage hc)
  have hS : IsOpen (Z.t ⁻¹' B.carrier ∩ c ⁻¹' U) :=
    (isOpen_Ioo.preimage Z.continuous_t).inter (hU.preimage hc)
  obtain ⟨P, hp, bound, supp, full⟩ := profile_taper hK hS
    (fun _ hz => ⟨hs hz.1, sub hz.2⟩) (B.h_nonneg.trans hh.le)
  refine ⟨P, hp, bound, fun _ hz => supp (subset_closure hz), ?_⟩
  exact fun z hz => slab_excess marginal P z hab hw fun y hy hy' =>
    full _ ⟨hy', show c (z/y) ∈ J by rw [inv y hy]; exact hz⟩

/--
Simultaneous excess cover over a set: everywhere in the set, either
the first two profiles both have excess or the last has excess.
-/
def TripleCover (σ : Measure (Z G)) (w : ℝ) (P Q R : Profile G) (S : Set (Z G)) : Prop :=
  ∀ z ∈ S, ((w < ∫ y, P (z/y) ∂σ) ∧ (w < ∫ y, Q (z/y) ∂σ)) ∨ (w < ∫ y, R (z/y) ∂σ)

section Approx

variable
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]

/-- Approximate a mask on one box by a continuous profile with guaranteed excess
throughout the inverse image of `J`. -/
lemma mask_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    (B : Box) {A J U : Set X} (hA : MeasurableSet A)
    (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (loss : (factorMeasure i c B.profile).real (U \ A) ≤ ε/2) :
    ∃ Q : Profile G, Continuous Q ∧
      i.m (B.profile.piece (c ⁻¹' A) ⊔ Q) - i.m (B.profile.piece (c ⁻¹' A)) ≤ ε ∧
      ∀ z, c z ∈ J → B.mass < ∫ y, Q (z/y) ∂σ := by
  let h := B.h + (ε/2) / B.ell
  have hh : B.h < h := lt_add_of_pos_right _ (by positivity)
  let D : Box := ⟨B.band, h, B.h_nonneg.trans hh.le⟩
  have growth : i.m D.profile - i.m B.profile = ε/2 := by
    rw [i.m_profile, i.m_profile]
    change h * B.ell - B.h * B.ell = _
    rw [← sub_mul, show h - B.h = _ from add_sub_cancel_left ..,
      div_mul_cancel₀ _ B.ell_pos.ne']
  obtain ⟨Q, hQ, bound, supp, excess⟩ := excess_taper marginal hc inv B hh hJ hU sub
  have hle : Q ≤ D.profile :=
    D.le_profile_iff.mpr ⟨fun z hz => (supp z hz).1, bound⟩
  have hBD : B ≤ D := ⟨le_rfl, hh.le⟩
  refine ⟨Q, hQ, ?_, excess⟩
  refine (extra_on i hc.measurable B.profile.piece_le hle (Box.profile_mono hBD)
    (hU.measurableSet.diff hA).compl ?_).trans ?_
  · intro z hz
    by_cases hq : Q z = 0
    · exact inf_le_left.trans (hq.le.trans (Profile.nonneg _ _))
    have ha : c z ∈ A := by
      by_contra hn
      exact hz ⟨(supp z hq).2, hn⟩
    rw [Profile.piece_apply_of_mem _ (hc.measurable hA) ha]
    exact inf_le_right
  · rw [compl_compl, growth]
    exact (add_le_add_left loss _).trans_eq (add_halves ε)

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]

lemma cover_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    {B D : Box} {w : ℝ} (hB : B.mass = w) (hD : D.mass = w)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := B.profile.piece (c ⁻¹' A)
    let Q₀ := D.profile.piece (c ⁻¹' A)
    let R₀ := B.profile.piece (c ⁻¹' Aᶜ)
    ∃ P Q R : Profile G, Continuous P ∧ Continuous Q ∧ Continuous R ∧
      i.m (P₀ ⊔ P) - i.m P₀ ≤ ε ∧
      i.m (Q₀ ⊔ Q) - i.m Q₀ ≤ ε ∧
      i.m (R₀ ⊔ R) - i.m R₀ ≤ ε ∧
      TripleCover σ w P Q R univ := by
  let ν := factorMeasure i c B.profile
  let ν' := factorMeasure i c D.profile
  -- The same two closed cores control both frames and both sides of the mask.
  obtain ⟨F, sF, F', sF', hF, hF', loss⟩ := two_cores (ν + ν') hA (half_pos hε)
  rw [measureReal_add_apply] at loss
  have small : ν.real (F ∪ F')ᶜ ≤ ε / 2 :=
    (le_add_of_nonneg_right measureReal_nonneg).trans loss.le
  have small' : ν'.real (F ∪ F')ᶜ ≤ ε / 2 :=
    (le_add_of_nonneg_left measureReal_nonneg).trans loss.le
  have left : F'ᶜ \ A ⊆ (F ∪ F')ᶜ :=
    fun _ hx h => h.elim (fun hf => hx.2 (sF hf)) hx.1
  have right : Fᶜ \ Aᶜ ⊆ (F ∪ F')ᶜ :=
    fun _ hx h => h.elim hx.1 (fun hf => hx.2 (sF' hf))
  have cover : univ ⊆ F'ᶜ ∪ Fᶜ := by
    intro x _
    by_cases hx : x ∈ A
    · exact .inl (fun hf => sF' hf hx)
    · exact .inr (fun hf => hx (sF hf))
  obtain ⟨J, T, hJ, hT, sJ, sT, he⟩ :=
    isCompact_univ.binary_compact_cover hF'.isOpen_compl hF.isOpen_compl cover
  obtain ⟨P, hP, mP, xP⟩ := mask_approx marginal i hc inv B hA hJ.isClosed hF'.isOpen_compl sJ
    hε ((measureReal_mono left).trans small)
  obtain ⟨Q, hQ, mQ, xQ⟩ := mask_approx marginal i hc inv D hA hJ.isClosed hF'.isOpen_compl sJ
    hε ((measureReal_mono left).trans small')
  obtain ⟨R, hR, mR, xR⟩ := mask_approx marginal i hc inv B hA.compl hT.isClosed hF.isOpen_compl sT
    hε ((measureReal_mono right).trans small)
  refine ⟨P, Q, R, hP, hQ, hR, mP, mQ, mR, fun z _ => ?_⟩
  rcases he.subset (mem_univ (c z)) with hj|ht
  · exact .inl ⟨hB.symm.trans_lt (xP z hj), hD.symm.trans_lt (xQ z hj)⟩
  · exact .inr (hB.symm.trans_lt (xR z ht))

end Approx

end OAI.NumberTheory.BSD.RADCOM.ST.Coset
