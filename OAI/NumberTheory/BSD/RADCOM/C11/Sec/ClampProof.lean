/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Subdegree

/-! Endpoint charges are pressure penalties with a linear shift. -/

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Topology Sheet

variable {C : Sheet} [C.Length] {d D : Deg C.Cut ℝ}

private lemma addCuts_full {V} (hd : d.FullOn V)
    {ι : Type} [Fintype ι] (F : ι → C.Cut) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (d.addCuts F a).FullOn V := by
  let p : Pens ι C.Cut := ⟨a, F⟩
  have he : d.addCuts F a = (d.penalize p).shift (∑ i, a i) := by
    refine Deg.ext (fun _ => Iff.rfl) fun x => ?_
    simp only [addCuts_deg, shift, deg_plus, deg_penalize, Pens.loss, p, Finset.sum_mul,
      mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he]
  exact (hd.penalize (p := p) ha).shift _

private lemma tendsto_penalty (hd : d.Law) (hD : D.Good)
    (h : ∀ Y, d.Reg Y → D.Reg Y ∧ D.deg Y = d.deg Y)
    {A B : C.Cut} (le : A ≤ B) (ha : d.Reg A) (hb : d.Reg B) (t : ℝ) :
    Tendsto (fun r ↦ (d.penalizeSeg A B r).H t - r * len A) atTop
      (𝓝 ((d.interval A B).H t + d.score t A)) := by
  have hs : d.Subdegree D := ⟨fun {_} hx => (h _ hx).1, fun {_} hx => (h _ hx).2.symm⟩
  have hw := hs.weak hd hD.weak
  have hlim := hw.tendsto_clamped ha hb le Pens.empty_nonneg (-t)
  rw [P_empty, neg_neg] at hlim
  rw [hw.feasible.H_interval_score ha le, sub_add_cancel]
  refine hlim.congr (fun r => ?_)
  rw [clamped, P, H, H]
  refine congrArg (fun s : Set ℝ => sSup s - r * len A) (Set.image_congr fun x _ => ?_)
  simp [score, penalize, penalizeSeg_deg, gap, inf_comm x A]
  ring

end OAI.NumberTheory.BSD.RADCOM.Deg

namespace OAI.NumberTheory.BSD.RADCOM.C11

public theorem clamp : Clamp where
  addCuts hd := Deg.addCuts_full hd
  penalizeSeg hd := by
    intro A B r hr
    exact (Deg.addCuts_full hd _ (fun _ ↦ hr)).shift _
  limit hd hD := Deg.tendsto_penalty hd hD.toGood

end OAI.NumberTheory.BSD.RADCOM.C11
