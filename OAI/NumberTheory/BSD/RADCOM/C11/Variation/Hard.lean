/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Cell
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.ClampedFamily

/-!
# Hard barriers

Excess pressure over the objective at A, inside [A,B]. Asymmetric
penalty barriers tending to infinity enforce clamping; converge
jointly with horizontal probes and strikes. The hard excess inherits
joint continuity and scaling.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Cell
variable (c : Cell L D)

def anchor (A : L) (x : QCol D) (t : ℝ) := (c.d.deg A).quad x + t * len A

def hard (A B : L) (x : QCol D) (t : ℝ) :=
  ((c.h x).restrict (· ∈ Set.Icc A B)).P .empty t - c.anchor A x t

lemma continuous_anchor (A : L) :
    Continuous (Function.uncurry (c.anchor A)) := by
  unfold Function.uncurry anchor; fun_prop

namespace Base
variable {c} (h : c.Base)
include h
variable {A B : L} (ha : c.d.Reg A) (hb : c.d.Reg B) (le : A ≤ B)

include ha

lemma anchor_eq (x t) : (c.h x).pObj .empty t A = c.anchor A x t := by
  simp [Deg.pObj, anchor, h.agree x ha]

include le in
lemma hard_le_iff (x t u) :
    c.hard A B x t ≤ u ↔
    ∀ V, (c.h x).Reg V → V ∈ Set.Icc A B →
      (c.h x).pObj .empty t V ≤ u + c.anchor A x t := by
  rw [hard, sub_le_iff_le_add]
  exact (h.full x).feasible.P_restrict_le_iff ⟨A, h.reg x ha, le_rfl, le⟩

lemma hard_self (x t) : c.hard A A x t = 0 := by
  refine le_antisymm ((h.hard_le_iff ha le_rfl ..).mpr ?_) ?_
  · intro V _ hV
    rw [le_antisymm hV.2 hV.1, h.anchor_eq ha, zero_add]
  · have hh := (h.hard_le_iff ha le_rfl x t _).mp le_rfl A (h.reg x ha) ⟨le_rfl,le_rfl⟩
    rw [h.anchor_eq ha] at hh
    linarith

include le in
lemma mono_hard (x) : Monotone (c.hard A B x) := by
  intro t u htu
  apply (h.hard_le_iff ha le ..).mpr
  intro V hV hmem
  have hh := (h.hard_le_iff ha le x u _).mp le_rfl V hV hmem
  rw [Deg.pObj, anchor] at hh ⊢
  linarith [mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr (len_mono hmem.1))]

omit ha in
private lemma continuous_clamp {r} (hr : 0 ≤ r) {U V}
    (hu : c.d.Reg U) (hv : c.d.Reg V) :
    Continuous (fun p : QCol D × ℝ => (c.h p.1).clamped .empty p.2 U V r) :=
  (h.pressure ((Pens.empty_nonneg.push hr U).push hr V)
    (by rintro ((i | _) | _); cases i; exact hu; exact hv)
    continuous_fst (continuous_snd.add continuous_const)).sub continuous_const

include hb le

lemma continuous_hard : Continuous (Function.uncurry (c.hard A B)) := by
  have obj {U} (hu : c.d.Reg U) :
      Continuous (fun p : QCol D × ℝ => (c.h p.1).pObj .empty p.2 U) := by
    simp_rw [h.anchor_eq hu]
    exact c.continuous_anchor U
  exact (Deg.continuous_restricted_P (D := fun p : QCol D × ℝ => c.h p.1) (t := Prod.snd)
    (fun p => (h.full _).relativeLaw) Pens.empty_nonneg le ha hb
    (fun p => ⟨h.reg _ ha, h.reg _ hb⟩) (obj ha) (obj hb)
    (fun _ hr _ _ hu hv => h.continuous_clamp hr hu hv)).sub (c.continuous_anchor A)

lemma scale_hard (x t) {s : ℝ} (hs : 0 < s) :
    c.hard A B (s • x) (s^2*t) = s^2 * c.hard A B x t := by
  have eq := Deg.scale_restricted_P (h.full x).relativeLaw (h.full (s • x)).relativeLaw
    Pens.empty_nonneg le (h.reg _ ha) (h.reg _ hb) (h.reg _ ha) (h.reg _ hb)
    (sq_pos_of_pos hs) t (fun R hR => h.scale ((Pens.empty_nonneg.push hR A).push hR B)
      (by rintro ((i | _) | _); cases i; exact ha; exact hb) x _ hs)
  rw [Pens.scale_empty] at eq
  rw [hard, hard, eq, anchor, anchor, HMat.quad_smul]
  ring

end Base

def barrier (A B : L) (x : QCol D) (t r s : ℝ) :=
  (c.h x).P ((Pens.single r A).push s B) (t + r) - c.anchor A x (t + r)

namespace Base
variable {c} (h : c.Base)
include h

lemma barrier_le_iff (A B x t r s b) :
    c.barrier A B x t r s ≤ b ↔
      ∀ V, (c.h x).Reg V →
        (c.h x).deg V + t * len V - c.anchor A x t -
          (r * gap A V + s * gap V B) ≤ b := by
  rw [barrier, sub_le_iff_le_add, (h.full x).P_le_iff]
  apply forall₂_congr
  intro V _
  rw [← sub_le_iff_le_add, Deg.pObj, Pens.loss_push, Pens.loss_single]
  exact iff_of_eq (congrArg (· ≤ b) (by
    unfold anchor
    linear_combination - r * gap_sub_rev V A))

/-- An asymmetric barrier dominates the hard pressure and is bounded above
by *any* fixed soft clamp once both penalties exceed its strength. -/
lemma barrier_joint {A B} (ha : c.d.Reg A) (hb : c.d.Reg B) (le : A ≤ B)
    {α : Type*} {l : Filter α}
    {X : α → QCol D} {T R S : α → ℝ} {x t}
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (hr : Tendsto R l atTop) (hs : Tendsto S l atTop) :
    Tendsto (fun i => c.barrier A B (X i) (T i) (R i) (S i)) l
      (𝓝 (c.hard A B x t)) := by
  have par := hx.prodMk_nhds ht
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have lim := ((h.continuous_hard ha hb le).tendsto (x, t)).comp par
    filter_upwards [lim.eventually (lt_mem_nhds hy)] with i hi
    refine lt_of_lt_of_le hi ((h.hard_le_iff ha le ..).mpr ?_)
    intro V hV hmem
    have d := (h.barrier_le_iff A B (X i) (T i) (R i) (S i) _).mp le_rfl V hV
    simpa [Deg.pObj, gap_of_le hmem.1, gap_of_le hmem.2, sub_le_iff_le_add] using d
  · have lim := ((h.full x).tendsto_clamped (h.reg _ ha) (h.reg _ hb) le
      Pens.empty_nonneg t).sub_const (c.anchor A x t)
    obtain ⟨r, hp, good⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (lim.eventually (gt_mem_nhds hy))).exists
    have ct := ((h.continuous_clamp hp ha hb).sub (c.continuous_anchor A)).tendsto (x, t)
    filter_upwards [(ct.comp par).eventually (gt_mem_nhds good),
      hr.eventually (eventually_ge_atTop r), hs.eventually (eventually_ge_atTop r)] with i hi hR hS
    refine lt_of_le_of_lt ((h.barrier_le_iff ..).mpr ?_) hi
    intro V hV
    have d := (h.full (X i)).feasible.clampedObj_le .empty (T i) A B r hV
    rw [Deg.clampedObj_eq, Deg.pObj, Pens.loss_empty] at d
    dsimp only [Function.comp_apply, Pi.sub_apply, Function.uncurry]
    linarith only [d, mul_le_mul_of_nonneg_right hR (gap_nonneg A V),
      mul_le_mul_of_nonneg_right hS (gap_nonneg V B)]

end Base
end Cell
end OAI.NumberTheory.BSD.RADCOM.Variation
