/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Mosaic
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Probe
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Side
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnLemmas
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict

/-!
# Scoring the middle
-/

noncomputable section
set_option synthInstance.maxSize 1024

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment.Mosaic
open Sheet MeasureTheory C11EC Energy Chamber
open scoped Matrix.Norms.Frobenius ENNReal

section
open Matrix

variable {β : Beta} {C : Sheet} [C.Length] [C.Complete]
variable {α : Type} [MeasurableSpace α]
variable {W : C.Ob} {c : Chamber} {μ : Measure α} {g : α → GVal} {v : α → ℝ}
local notation "T" => c.trial β μ g v

/-- The two axes and their sum separate symmetric binary forms. The axes
alone give the two diagonal chamber tests by positive linear combination. -/
private lemma large_of_primitive
    {J : Label W.End α} {D : Deg C.Cut (β.Form (Fin 2))}
    (hlaw : J.law = (T).ν) (hd : ∀ X, 0 ≤ X → (D.test X).Law)
    (score : ∀ z : Fin 2 → ℤ, IsCoprime (z 0) (z 1) →
      let X := β.sq (fun i => z i)
      J.Scored (D.test X) (fun x => X.dot ((T).s x))) :
    (T).Large W D := by
  let P (X : β.Form (Fin 2)) := 0 ≤ X ∧ J.Scored (D.test X) (fun x => X.dot ((T).s x))
  have axis (i j : ℤ) (h : IsCoprime i j) : P (β.sq ![i,j]) := by
    refine ⟨β.sq_nonneg _, ?_⟩
    have e : (fun k => ((![i,j] k : ℤ) : ℝ)) = ![(i : ℝ),(j : ℝ)] := by ext k; fin_cases k <;> simp
    simpa only [e] using score ![i,j] h
  have h₀ : P (β.sq ![1,0]) := by simpa using axis 1 0 ⟨1,0,by norm_num⟩
  have h₁ : P (β.sq ![0,1]) := by simpa using axis 0 1 ⟨0,1,by norm_num⟩
  have h₂ : P (β.sq ![1,1]) := by simpa using axis 1 1 ⟨1,0,by norm_num⟩
  have scale {X} (h : P X) {r : ℝ} (hr : 0 ≤ r) : P (r • X) := by
    refine ⟨smul_nonneg hr h.1, ?_⟩
    simp only [Deg.test_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact h.2.mul hr
  have plus {X Y} (h : P X) (k : P Y) : P (X + Y) := by
    refine ⟨add_nonneg h.1 k.1, ?_⟩
    simp only [Deg.test_add, map_add, LinearMap.add_apply]
    exact h.2.add k.2 (hd _ h.1) (hd _ k.1)
  have hp : P (T).p.sq := by
    have e : c.p = (1000 : ℝ) • c.pair 1 0 := by
      cases h : c.pos <;> ext i <;> fin_cases i <;> simp [p, pair, h]
    rw [trial, Beta.probe_sq, e, Beta.sq, Form.sq_smul]
    apply scale _ (sq_nonneg _)
    cases h : c.pos <;> simp [pair, h] <;> first | exact h₀ | exact h₁
  have hq : P (T).q.sq := by
    have e : c.q = (999 : ℝ) • c.pair 0 1 := by
      cases h : c.pos <;> ext i <;> fin_cases i <;> simp [q, pair, h]
    rw [trial, Beta.probe_sq, e, Beta.sq, Form.sq_smul]
    apply scale _ (sq_nonneg _)
    cases h : c.pos <;> simp [pair, h] <;> first | exact h₀ | exact h₁
  refine ⟨J, hlaw, P, ⟨plus hp hq, plus hp (scale hq (by norm_num [trial])),
    fun _ h => h.1, ?_⟩, fun _ h => h.2⟩
  intro X Y h
  have a := h _ h₀
  have b := h _ h₁
  have d := h _ h₂
  simp [Beta.sq_dot, Form.quad, Form.bilin_eq, SymMat.ev_eq, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two] at a b d
  ext k i j
  cases k
  fin_cases i <;> fin_cases j <;>
    linarith! only [a, b, d, (X ()).isSymm.apply 0 1, (Y ()).isSymm.apply 0 1]

end

variable {I : Type} [Fintype I] {S : Finset TBin} [Nonempty S]

def event (t : I → S) : Set (SVal I) := Prod.snd ⁻¹' (GVal.bins S ⁻¹' {t})

lemma mevent (t : I → S) : MeasurableSet (event t) :=
  measurable_snd (GVal.bins_measurable S .of_discrete)

lemma probeVec_ones (z : BVec) :
    probeVec (ones (I := I)) z = fun ij : I × Fin 2 => (z ij.2 : ℝ) := by
  funext ij
  simp [probeVec]

lemma colProbe_ones (z : BVec) :
    colProbe (ones (I := I)) z = fun _ => ⟨1, fun i => z i⟩ := by
  rw [colProbe, probeVec_ones]
  funext i; simp [PProbe.arr, probePhase]

lemma score_meas (c : Chamber) (β : Beta) (ε : I → ℤ) (X : β.Form (Fin 2)) :
    Measurable (fun x => X.dot (c.score β (SVal.total x) (SVal.mass ε x))) := by
  have hc := SVal.continuous_total (I := I)
  have hh : Continuous c.h := continuous_of_discreteTopology
  exact (X.dot.continuous_of_finiteDimensional.comp
    ((symmetrize β).continuous_of_finiteDimensional.comp
      (hc.fst.add ((SVal.continuous_mass ε).smul (hh.comp hc.snd))))).measurable

variable [DecidableEq I] {ε : I → ℤ} {c : Chamber}

lemma score_eq (β : Beta) (z : BVec) {x : SVal I} {B : TBin} (hx : c.d + x.total.t = B) :
    Spectrum.shearScore ones z ε B x =
      (β.sq (fun i => z i)).dot (c.score β x.total (x.mass ε)) := by
  have hg : x.total.g = ∑ i, (x.2 i).g := Prod.fst_sum ..
  rw [Spectrum.shearScore, probeVec_ones, GVal.wordG, quadM_blocks, Beta.sq_dot,
      score, symmetrize_quad, Chamber.h, Chamber.R, hx, ← quadL_apply _ (fun i => (z i : ℝ)),
      map_add, map_smul, map_smul, hg, map_sum]
  simp only [quadL_apply, smul_eq_mul, quadM_realM]
  change -((↑(qval B.adjugate z) : ℝ) / _) * x.mass ε + _ =
    _ + x.mass ε * (_ * ↑(qval B.adjugate z))
  ring

variable {C : Sheet} [C.Length] [C.Complete] [C.Tensor] {W : C.Ob} [Nonempty I]
variable {β : Beta} {L : Label W.End GVal} {J : Label (W.word I).End (SVal I)}

omit [DecidableEq I] [Nonempty I] in
lemma Y_proj (ht : Spectrum.Tagged L J) (t : I → S) (κ : Type) [Finite κ] :
    (J.cols κ).proj (event t) = ((L.wordSel S I).cols κ {t}).arr := by
  have h : J.proj (event t) = (L.wordSel S I {t}).arr :=
    (J.proj_snd (GVal.bins_measurable S .of_discrete)).symm.trans (by rw [ht]; rfl)
  erw [Label.cols, Label.proj_column, h]; rfl

variable [C.Rectangle] [C.ProductLength]

omit [DecidableEq I] [Nonempty I] in
lemma ae_shift {b : ℝ} (ht : Spectrum.Tagged L J) (hg : GradeLabel b S L.law)
    (c : Chamber) (t : I → S) :
    ∀ᵐ x ∂(J.law.restrict (event t)), c.d + x.total.t = c.shift t := by
  have := hg.prob
  have hl : MeasurePreserving Prod.snd J.law (Measure.pi (fun _ => L.law)) := by
    rw [← L.law_power, ← ht]
    exact ⟨measurable_snd, (Label.law_map _ measurable_snd).symm⟩
  have he : ∀ᵐ x ∂J.law, ∀ i, (x.2 i).t ∈ S := ae_all_iff.mpr fun i =>
    ((measurePreserving_eval (fun _ => L.law) i).comp hl).quasiMeasurePreserving.ae hg.t_mem
  refine (ae_restrict_iff' (mevent _)).mpr (he.mono fun x hx (hx' : GVal.bins S x.2 = t) => ?_)
  simp [SVal.total, GVal.t, shift, ← hx', GVal.bins, GVal.bin_val S (hx _)]
  exact Prod.snd_sum ..

variable [DecidableEq Γ] {sys : c.System S ε}

omit [Nonempty I] in
lemma law_sum (sys : c.System S ε) (ht : Spectrum.Tagged L J) (hg : GradeLabel β S L.law) :
    (c.trial β J.law SVal.total (SVal.mass ε)).ν =
      ∑ t : I → S, Nat.card (middle (c.shift t)) • J.law.restrict (event t) := by
  have hj : J.law = Measure.sum (fun t : I → S => J.law.restrict (event t)) := by
    have hu : (⋃ t : I → S, event t) = Set.univ := Set.eq_univ_of_forall fun _ => Set.mem_iUnion.mpr ⟨_,rfl⟩
    rw [← Measure.restrict_iUnion _ mevent, hu, Measure.restrict_univ]
    · intro t u h
      exact Set.disjoint_left.mpr fun x (hx : GVal.bins S x.2 = t) hx' => h (hx.symm.trans hx')
  change J.law.withDensity _ = _
  nth_rw 1 [hj]
  rw [withDensity_sum, Measure.sum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← withDensity_const]
  apply withDensity_congr_ae
  filter_upwards [ae_shift ht hg c t] with x hx
  rw [Chamber.R, hx, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← ENNReal.ofReal_natCast]
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr (sys.neg t).le)).symm

variable [C.Ab] [C.Linear KB] {w : Plane β W} {Q : WordOps W}
variable (m : Mosaic sys w L Q)

lemma piece (ht : Spectrum.Tagged L J) (hg : GradeLabel β S L.law)
    (hs : Spectrum.Sheared Q w J) (t : I → S) :
    ∃ M : Label ((m.patch.pile (fun i => (m.R i).Y)).part t).End (SVal I),
      M.law = Nat.card (middle (c.shift t)) • J.law.restrict (event t) ∧
      ∀ z : BVec, IsCoprime (z 0) (z 1) →
        let X := β.sq (fun i => z i)
        let d := w.words.chart (fun _ : I => ⟨1, fun i => z i⟩)
        M.Scored (d.free.D (m.patch.piece (m.R t).Y t))
          (fun x => X.dot (c.score β x.total (x.mass ε))) := by
  rw [m.patch.pile_part, Selector.stack_part]
  let M := J.cols (middle (c.shift t))
  have hcut : M.cut (event t) = (m.patch.sel (m.R t).Y).cut {t} := by
    rw [Label.cut, Y_proj ht, ← m.Y_sel]; rfl
  have hY : ((W.word I).columnShell.free (w.chart I).Reg).η (m.R t).Y =
      (W.word I).cols (middle (c.shift t)) := (m.Y_rat t).on.src.symm
  have hl : (M.sub (M.cut (event t))).law =
      Nat.card (middle (c.shift t)) • J.law.restrict (event t) := by
    rw [Label.law_sub_cut _ (mevent t), Label.law_cols, Measure.restrict_smul]
  rw [← hcut, hY]
  refine ⟨_, hl, fun z hz => ?_⟩
  let p : I → PProbe := fun _ => ⟨1, fun i => z i⟩
  have hy : M.Scored ((w.words.chart p).free.D (m.R t).Y)
      (Spectrum.shearScore ones z ε (c.shift t)) := by
    rw [(m.eval t).Y_eq]
    have hy := hs.shear ones z hz ε (sys.neg t).ne (sys.lim t).shear
      ((Q.point I).frame_spec (sys.lim t).H)
    rw [colProbe_ones] at hy
    exact hy
  intro X d
  rw [Patch.piece, ← hcut]
  refine (hy.sub (m.law p).law (m.law p).full hY (event t)).congr
    (score_meas c β ε X) ?_
  rw [hl]
  exact Measure.ae_smul_measure ((ae_shift ht hg c t).mono fun _ hx => score_eq β z hx) _

public theorem large
    (ht : Spectrum.Tagged L J) (hg : GradeLabel β S L.law) (hs : Spectrum.Sheared Q w J)
    (hd : ∀ X, 0 ≤ X → ((probe I w).test X).Law)
    : let T := c.trial β J.law SVal.total (SVal.mass ε)
      T.Valid
        → m.ribbon.Y.obj.rk = T.rank ∧ T.Large m.ribbon.Y.obj ((probe I w).free.D m.ribbon.Y) := by
  intro T _
  let t := m.patch.pile (fun i => (m.R i).Y)
  choose M hM hscore using m.piece ht hg hs
  have stab (p : I → PProbe)
      : (w.words.chart p).free.Stable t (fun i => m.patch.piece (m.R i).Y i) m.ribbon.Y :=
    (m.law p).paste (fun i => (m.Y_rat i).ok_src)
  have obj : m.ribbon.Y.obj = t.total := (stab 0).total.symm
  have hlaw : (t.label M).law = T.ν :=
    (t.law_label _).trans ((Finset.sum_congr rfl (fun i _ => hM i)).trans (law_sum sys ht hg).symm)
  rw [obj]
  refine ⟨by rw [Trial.rank, ← hlaw, Label.law_real_univ, Ob.Hom.rr_one],
    large_of_primitive (J := t.label M) (c := c) (μ := J.law)
      (g := SVal.total) (v := SVal.mass ε) hlaw ?_ ?_⟩
  · intro X hX
    change (((probe I w).free.test X).D m.ribbon.Y).Law
    erw [← Chart.free_test]
    exact (Chart.FreeTheory.law (hd X hX)).law (stab 0).ok
  · intro z hz
    let p : I → PProbe := fun _ => ⟨1, fun i => z i⟩
    change (t.label M).Scored (((probe I w).free.test (β.sq (fun i => z i))).D m.ribbon.Y) _
    erw [probe_test_sq_free]
    exact Label.Scored.stack (m.law p).law (stab p) (score_meas c β ε _) (fun i => hscore i z hz)

end OAI.NumberTheory.BSD.RADCOM.C11.Moment.Mosaic
