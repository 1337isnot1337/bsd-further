/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Decode
import OAI.NumberTheory.ClopenLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Realization of trial-cell expression masses

Expression events are clopen in the compact bit space. The kernel valuation
gives modularity. Equal kernel lengths for equal events then give monotonicity,
so the clopen law applies. We transfer the Borel measure to the product
σ-algebra before using the additional clock laws of a good cell.
-/

open MeasureTheory Set Filter
namespace OAI.NumberTheory.BSD.RADCOM.Trials

public lemma event_top : event .top = univ := rfl
public lemma event_bot : event .bot = ∅ := rfl
public lemma event_inf (e f) : event (.inf e f) = event e ∩ event f := rfl

public lemma measurableSet_event (e) : MeasurableSet (event e) := by
  induction e with
  | top => exact .univ
  | bot => exact .empty
  | var i => exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k

lemma clopen_event (e) : IsClopen (event e) := by
  induction e with
  | top => exact isClopen_univ
  | bot => exact isClopen_empty
  | var i => exact (isClopen_discrete {true}).preimage (continuous_apply i)
  | sup _ _ h k => exact h.union k
  | inf _ _ h k => exact h.inter k

private lemma event_sup (e f) : event (.sup e f) = event e ∪ event f := rfl

section Borel

local instance : MeasurableSpace Ω := borel Ω
local instance : BorelSpace Ω := ⟨rfl⟩

private lemma borel_law (v : Expr → ℝ) (zero : v .bot = 0)
    (mono : ∀ ⦃e f⦄, event e ⊆ event f → v e ≤ v f)
    (modular : ∀ e f, v (.sup e f) + v (.inf e f) = v e + v f) :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = v e := by
  have eq {e f} (h : event e = event f) : v e = v f :=
    le_antisymm (mono h.subset) (mono h.symm.subset)
  have nonneg (e) : 0 ≤ v e := by
    rw [← zero]
    exact mono (empty_subset _)
  have split (a b x : Expr) :
      gapMass PosExpr.inf v (.inf a x) b + gapMass PosExpr.inf v a (.sup b x) =
        gapMass PosExpr.inf v a b := by
    have union : v (.inf a (.sup b x)) = v (.sup (.inf a b) (.inf a x)) := by
      apply eq
      rw [event_inf, event_sup, event_sup, event_inf, event_inf, inter_union_distrib_left]
    have inter : v (.inf (.inf a x) b) = v (.inf (.inf a b) (.inf a x)) := by
      apply eq
      simp only [event_inf]
      rw [inter_comm (event a ∩ event b), ← inter_assoc,
        inter_eq_self_of_subset_left inter_subset_left]
    unfold gapMass
    rw [union, inter]
    linarith only [modular (.inf a b) (.inf a x)]
  obtain ⟨μ, fin, _, mass, _⟩ := (clopen_law_iff event PosExpr.inf PosExpr.sup v
    clopen_event event_inf (fun _ _ => Subset.rfl) .top .bot event_top zero).mp
    ⟨nonneg, mono, split⟩
  exact ⟨μ, fin, mass⟩

end Borel

/-- A monotone modular assignment to expression events comes from a finite
measure on the product σ-algebra exactly when the empty event has mass zero. -/
public theorem cylinder_law_iff (v : Expr → ℝ) :
    (v .bot = 0 ∧ (∀ ⦃e f⦄, event e ⊆ event f → v e ≤ v f) ∧
      ∀ e f, v (.sup e f) + v (.inf e f) = v e + v f) ↔
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = v e := by
  constructor
  · rintro ⟨zero, mono, modular⟩
    obtain ⟨μ, _, hμ⟩ := borel_law v zero mono modular
    have m : Measurable[borel Ω] (id : Ω → Ω) := by
      let : MeasurableSpace Ω := borel Ω
      let : BorelSpace Ω := ⟨rfl⟩
      exact Measurable.of_eval (fun i => (continuous_apply i).measurable)
    refine ⟨@Measure.map _ _ (borel Ω) _ id μ, inferInstance, fun e => ?_⟩
    rw [Measure.real, Measure.map_apply m (measurableSet_event e)]
    exact hμ e
  · rintro ⟨μ, fin, mass⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← mass, event_bot, measureReal_empty]
    · intro e f h
      rw [← mass, ← mass]
      exact measureReal_mono h
    · intro e f
      rw [← mass, ← mass, ← mass, ← mass, event_sup, event_inf]
      exact measureReal_union_add_inter (measurableSet_event f)

namespace Cell

open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] {c : Cell C}

/-- For positive scale the colength law exists exactly when kernel lengths
depend only on the event. The kernels themselves need no order hypothesis. -/
public theorem colength_law_iff (hρ : 0 < c.ρ) :
    (∀ e f, event e = event f → len (c.kern e) = len (c.kern f)) ↔
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = c.mass (c.kern e) := by
  constructor
  · intro ext
    apply (cylinder_law_iff (fun e => c.mass (c.kern e))).mp
    refine ⟨?_, ?_, ?_⟩
    · change (c.host.rk - len c.host.full) / _ = 0
      simp
    · intro e f h
      -- Intersecting with f preserves e's event and joins the two kernels.
      have same := ext (.inf e f) e (inter_eq_self_of_subset_left h)
      have bound : len (c.kern f) ≤ len (c.kern (.inf e f)) :=
        len_mono (show c.kern f ≤ c.kern e ⊔ c.kern f from le_sup_right)
      exact div_le_div_of_nonneg_right (sub_le_sub_left (bound.trans_eq same) _) hρ.le
    · intro e f
      unfold mass
      change (_ - len (c.kern e ⊓ c.kern f)) / _ + (_ - len (c.kern e ⊔ c.kern f)) / _ = _
      rw [← add_div, ← add_div, sub_add_sub_comm, len_val, ← sub_add_sub_comm]
  · rintro ⟨μ, _, realize⟩ e f h
    have eq : c.mass (c.kern e) = c.mass (c.kern f) := by
      rw [← realize, ← realize, h]
    exact sub_right_injective ((div_left_inj' hρ.ne').mp eq)

namespace Good
variable (h : c.Good)
include h

public lemma kern_anti {e f} (k : event e ⊆ event f) :
    c.kern f ≤ c.kern e := by
  classical
  refine h.imp (fun p => ?_)
  let ω i := decide (p i)
  have : (fun i => ω i = true) = p := by simp [ω]
  rw [← this]
  exact @k ω

public lemma kern_le (e) : c.kern e ≤ c.host.full :=
  h.kern_anti (e := .bot) (empty_subset _)

public lemma exists_realization :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ ∀ e, μ.real (event e) = c.mass (c.kern e) := by
  apply (colength_law_iff h.ρ_pos).mp
  intro e f he
  exact congrArg len (le_antisymm (h.kern_anti he.symm.subset) (h.kern_anti he.subset))

end Good

@[expose] public section
open scoped symmDiff

structure Realization (c : Cell C) (μ : Measure Ω) : Prop extends c.Good where
  finite : IsFiniteMeasure μ
  realize (e) : μ.real (event e) = c.mass (c.kern e)

namespace Realization

variable {μ : Measure Ω} (h : c.Realization μ)
include h

lemma dist_kern (e f) :
    dist (c.kern e) (c.kern f) = c.ρ * μ.real (event e ∆ event f) := by
  have := h.finite
  rw [symmDiff_eq_sup_sdiff_inf]
  change _ = _ * μ.real (event (.sup e f) \ event (.inf e f))
  have hs : event (.inf e f) ⊆ event (.sup e f) := fun _ k => Or.inl k.1
  rw [measureReal_sdiff hs (measurableSet_event _), h.realize,
    h.realize, Cut.dist_eq, d1_eq, gap_eq, gap_eq, inf_comm (c.kern f)]
  change _ = _ * (c.mass (c.kern e ⊓ c.kern f) - c.mass (c.kern e ⊔ c.kern f))
  rw [mass, mass, ← sub_div, mul_div_cancel₀ _ h.ρ_pos.ne']
  linarith only [len_val (c.kern e) (c.kern f)]

lemma ae_eq (e f) (k : c.kern e = c.kern f) : event e =ᵐ[μ] event f := by
  have := h.finite
  rw [← measure_symmDiff_eq_zero_iff, ← measureReal_eq_zero_iff,
    ← mul_eq_zero_iff_left h.ρ_pos.ne', ← h.dist_kern, k, dist_self]

lemma ae_le {e f} (k : c.kern f ≤ c.kern e) : event e ≤ᵐ[μ] event f :=
  (h.ae_eq e (.inf e f) (sup_eq_left.mpr k).symm).mono fun _ hx hy =>
    (hx.mp hy).2

lemma total : μ.real univ = c.box.mass := by
  rw [← event_top, h.realize]
  change (c.host.rk - len (⊥ : C.Cut)) / _ = _
  simp only [Cut.len_bot, sub_zero, h.rank, mul_div_cancel_left₀ _ h.ρ_pos.ne']

lemma clock_measure {A} (k : A ≤ c.box) : μ.real (event (clock A)) = A.mass :=
  (h.realize _).trans (h.clock_mass k)

lemma clock_mono {A B} (k : A ≤ B) (l : B ≤ c.box) :
    event (clock A) ≤ᵐ[μ] event (clock B) :=
  h.ae_le (h.clock_le k l)

lemma clock_excludes {A B} (ka : A ≤ c.box) (kb : B ≤ c.box) (d : A.Disj B.band) :
    event (clock A) ≤ᵐ[μ] (event (clock B))ᶜ :=
  (h.ae_eq (.inf (clock A) (clock B)) .bot (h.clock_disj ka kb d)).mono
    (fun _ hx ha hb => hx.mp ⟨ha, hb⟩)

end Realization
end

end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials
