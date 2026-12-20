/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped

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
  obtain ⟨c,hc⟩ := hD.bdd
  have hw : d.Weak := by
    refine ⟨hd, ?_, ⟨c, fun x hx ↦ (h x hx).2 ▸ hc (h x hx).1⟩,
      hD.host.imp fun _ hu _ hx ↦ hu (h _ hx).1⟩
    intro x hx b hb'
    rw [← (h x hx).2] at hb'
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hD.usc.eventually (x := x) (fun _ ↦ hb')] with y hy hy'
    exact (h y hy').2 ▸ hy (h _ hy').1
  have hlim := hw.tendsto_clamped ha hb le Pens.empty_nonneg (-t)
  rw [P_empty, neg_neg] at hlim
  have target : (d.interval A B).H t + d.score t A = (d.restrict (· ∈ Set.Icc A B)).H t := by
    let : Fact (A ≤ B) := ⟨le⟩
    let : LenZero (Set.Icc A B) := ⟨sub_self (len A)⟩
    obtain ⟨b,hb⟩ := hw.bdd
    have fi : (d.interval A B).Feasible :=
      { nonempty := ⟨⊥, ha⟩
        bdd := ⟨b - d.deg A, fun _ hx ↦ sub_le_sub_right (hb hx) _⟩ }
    have fr := hw.feasible.restrict (r := (· ∈ Set.Icc A B)) ⟨A,ha,le_rfl,le⟩
    rw [← eq_sub_iff_add_eq]
    apply le_antisymm
    · rw [fi.H_le_iff]
      intro x hx
      rw [score_interval]
      exact sub_le_sub (fr.score_le_H t (x := x.val) ⟨hx,x.prop⟩) le_rfl
    · rw [sub_le_iff_le_add, fr.H_le_iff]
      intro x hx
      change d.score t x ≤ _
      rw [← sub_le_iff_le_add, ← score_interval d A B t ⟨x,hx.2⟩]
      exact fi.score_le_H t hx.1
  rw [target]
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
