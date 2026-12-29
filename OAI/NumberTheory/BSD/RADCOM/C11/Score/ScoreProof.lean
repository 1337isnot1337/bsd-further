/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Gluing
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Ops

/-!
# Charges and central shifts of scores
-/

noncomputable section
open MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Sheet Set Filter
  Topology

namespace OAI.NumberTheory.BSD.RADCOM.Label.Scored

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]
variable {L : Label X.End α} {D : Deg C.Cut ℝ} {s : α → ℝ}

omit [C.Length] [C.Complete] in
private lemma meetId (U V K : C.Cut) :
    (U ⊓ K) ⊓ (V ⊓ K) = (U ⊓ V) ⊓ K := by
  rw [inf_inf_inf_comm, inf_idem]

/-- A charge on an event lowers the strike on that event only. Split
off the intersection first, so that its rank pays for the entire charge. -/
private lemma one_charge (h : L.Scored D s) (hd : D.Law)
    {E} (he : MeasurableSet E) {w : ℝ} (hw : 0 ≤ w) :
    let d := D.plus (fun U => w * len (U ⊓ L.cut E))
    d.Law ∧ L.Scored d (fun x => s x + E.indicator (fun _ => w) x) := by
  intro d
  have hi := h.integrable.add ((integrable_const w).indicator he)
  refine ⟨hd.plus _ (by simp [Cut.len_bot]) ?_,
    h.measurable.add (measurable_const.indicator he), hi, h.reg, ?_, ?_⟩
  · intro U V
    rw [← mul_add, ← mul_add, ← len_val, meetId]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (len_mono
      (sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)))) hw
  · intro F hf
    rw [Deg.deg_plus, h.eq hf, ← L.cut_inter hf he, cutMass L (hf.inter he),
      integral_add h.integrable.integrableOn ((integrable_const w).indicator he),
      setIntegral_indicator he, setIntegral_const, smul_eq_mul, mul_comm w]
  · intro U hu t
    obtain ⟨hl, hr, step⟩ := h.split hd he he.compl disjoint_compl_right hu
      (by rw [union_compl_self, L.cut_univ]; exact h.le' hd hu) t
    rw [← integral_add_compl he (int_payoff (s := fun x => s x + E.indicator (fun _ => w) x) hi t)]
    apply le_trans _ (add_le_add
      ((h.event_bound' hd he hl inf_le_right (t - w)).trans_eq (setIntegral_congr_fun he
        (fun x hx => by simp [hx, sub_sub_eq_add_sub])))
      ((h.event_bound' hd he.compl hr inf_le_right t).trans_eq (setIntegral_congr_fun he.compl
        (fun x hx => by simp [show x ∉ E from hx]))))
    rw [Deg.score, Deg.deg_plus]
    unfold Deg.score at *
    linarith only [step]

public lemma charges (h : L.Scored D s) (hd : D.Law)
    {ι : Type} [Fintype ι] {E : ι → Set α} {w : ι → ℝ}
    (he : ∀ i, MeasurableSet (E i)) (hw : ∀ i, 0 ≤ w i) (z : ℝ) :
    L.Scored
      (D.plus (fun U => (∑ i, w i * len (U ⊓ L.cut (E i))) + z * len U))
      (fun x => s x + (∑ i, (E i).indicator (fun _ => w i) x) + z) := by
  have all (T : Finset ι) :
      let d := D.plus (fun U => ∑ i ∈ T, w i * len (U ⊓ L.cut (E i)))
      d.Law ∧ L.Scored d (fun x => s x + ∑ i ∈ T, (E i).indicator (fun _ => w i) x) := by
    classical
    induction T using Finset.induction with
    | empty => simpa [Deg.plus] using And.intro hd h
    | @insert i T hi ih =>
      simpa only [Deg.plus, Finset.sum_insert hi, ← add_assoc, add_right_comm _ (w i * _),
        add_right_comm _ ((E i).indicator _ _)] using ih.2.one_charge ih.1 (he i) (hw i)
  exact ((all Finset.univ).2.shift' z).same' ⟨fun _ => Iff.rfl, fun {_} _ => add_assoc ..⟩

variable [C.Ab] [Nonempty α]

private def center (L : Label X.End α) (g : α → ℝ) : Deg C.Cut ℝ where
  Reg := L.Stable
  deg U := ∫ x, g x ∂(L.sub U).law

private lemma law_sup {U V} (hu : L.Stable U) (hv : L.Stable V) :
    (L.sub U).law + (L.sub V).law = (L.sub (U ⊓ V)).law + (L.sub (U ⊔ V)).law := by
  ext E he
  rw [← ofReal_measureReal (μ := (L.sub U).law + _),
    ← ofReal_measureReal (μ := (L.sub (U ⊓ V)).law + _), measureReal_add_apply,
    measureReal_add_apply, law_sub_real hu he, law_sub_real hv he,
    law_sub_real (hu.inf hv) he, law_sub_real (hu.sup hv) he,
    sup_inf_cut hu hv, ← meetId, len_val]

private lemma center_law {g} (ig : Integrable g L.law) : (center L g).Law where
  sup := Stable.sup
  inf := Stable.inf
  bot := L.stable_bot
  deg_bot := by
    have e := L.law_sub_cut MeasurableSet.empty
    rw [cut_empty, Measure.restrict_empty] at e
    change (∫ x, g x ∂(L.sub ⊥).law) = 0
    rw [e, integral_zero_measure]
  supermod {U V} hu hv := by
    change L.Stable U at hu
    change L.Stable V at hv
    have i {U} (hu : L.Stable U) := ig.mono_measure (law_sub_le hu)
    simp only [center]
    rw [← integral_add_measure (i hu) (i hv), law_sup hu hv,
      integral_add_measure (i (hu.inf hv)) (i (hu.sup hv))]

variable {β : Type} [MeasurableSpace β] [Nonempty β]

private lemma center_scored {f : α → β} (hf : Measurable f) {g} (hg : Measurable g)
    (ig : Integrable g (L.map f).law) :
    L.Scored (center (L.map f) g) (fun x => g (f x)) where
  measurable := hg.comp hf
  integrable := by
    rw [L.law_map hf, integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable] at ig
    exact ig
  reg E := (L.stable_cut E).map f
  eq {E} he := by
    simp only [center]
    rw [← map_sub (L.stable_cut E) hf, law_map _ hf, L.law_sub_cut he,
      integral_map hf.aemeasurable hg.aestronglyMeasurable]
  bound {U} hu t := by
    change (L.map f).Stable U at hu
    have iu := ig.mono_measure (law_sub_le hu)
    have p : (center (L.map f) g).score t U ≤ ∫ x, (g x - t)⁺ ∂(L.map f).law := by
      apply le_trans _ (integral_mono_measure (law_sub_le hu)
        (.of_forall fun _ => posPart_nonneg _) (int_payoff ig t))
      have r := integral_mono (iu.sub (integrable_const t)) (int_payoff iu t)
        (fun _ => le_posPart _)
      rw [integral_sub' iu (integrable_const t), integral_const,
        law_sub_real hu MeasurableSet.univ, cut_univ, inf_eq_left.mpr hu.1, smul_eq_mul,
        mul_comm] at r
      exact r
    rw [L.law_map hf, integral_map hf.aemeasurable (by fun_prop)] at p
    exact p

public lemma shifted (h : L.Scored D s) (hd : D.Law)
    {f : α → β} {D' g} (hf : Measurable f) (k : (L.map f).Shifted D D' g) :
    L.Scored D' (fun x => s x + g (f x)) := by
  refine (h.add' (center_scored hf k.measurable k.integrable) hd (center_law k.integrable)).same'
    ⟨fun U => ?_, fun hu => (k.eq hu.1).symm⟩
  rw [← k.iff]
  exact ⟨And.left, fun hu => ⟨hu, k.stable hu⟩⟩

public section
alias full := full'
alias deg_full := deg_full'
alias H := H'
alias slope := slope'
alias lo := lo'
alias hi := hi'
alias event_bound := event_bound'
alias congr := congr'
alias map := map'
alias add := add'
alias mul := mul'
end

end OAI.NumberTheory.BSD.RADCOM.Label.Scored
