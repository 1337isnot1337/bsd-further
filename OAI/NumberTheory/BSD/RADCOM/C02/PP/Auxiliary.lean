/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Metric
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Extraction of cube auxiliary distance -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.AR Obj Set MeasureTheory Filter
open scoped Topology

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}
variable {E : Env X} [E.Laws] {v : Value E}

/-- Generator map, with arbitrary fallback. -/
def letter (E : Env X) [E.Laws] (x : X A L) : Obj E A L := by
  classical
  exact if h : E.Gen x then atom h else 0

lemma letter_eq {x : X A L} (hx : E.Gen x) : letter E x = atom hx := dite_eq_left hx

namespace Reach

variable (h : Reach v)

def auxD (h : Reach v) : ∀ ⦃A L⦄, X A L → X A L → ℝ := fun _ _ x y => h.d (letter E x) (letter E y)

lemma auxD_atom {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.auxD x y = h.d (atom hx) (atom hy) := by rw [auxD, letter_eq hx, letter_eq hy]

open OAI.NumberTheory.Transcendence.Schanuel.CAT in
lemma cross_d (P Q R S : Obj E A L) :
    (h.d P S ^ 2 + h.d Q R ^ 2 - h.d P R ^ 2 - h.d Q S ^ 2) / 2 ≤
    h.d P Q * h.d R S :=
  cross_le (h.map P) (h.map Q) (h.map R) (h.map S)

lemma quad_d {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.auxD (X.ten x x) (X.ten y y) ^ 2 + h.auxD (X.ten x y) (X.ten y x) ^ 2 ≤
    4 * h.auxD x y ^ 2 := by
  rw [h.auxD_atom (hx.ten hx) (hy.ten hy), h.auxD_atom (hx.ten hy) (hy.ten hx),
    h.auxD_atom hx hy, ← ten_atom hx hx, ← ten_atom hy hy, ← ten_atom hx hy, ← ten_atom hy hx]
  have k := h.cross_d (ten (atom hx) (atom hx)) (ten (atom hx) (atom hy))
    (ten (atom hy) (atom hx)) (ten (atom hy) (atom hy))
  rw [h.d_tail, h.d_tail, h.d_head, h.d_head] at k
  linarith only [k]

lemma rawHalf_eq {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    E.rawHalf x y = (reach_first E).d (atom hx) (atom hy) ^ 2 / 2 := by
  rw [(reach_first E).d_sq, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [fee_atom_first, Env.rawHalf]

lemma d_triangle4 (P Q R S : Obj E A L) :
    h.d P Q ≤ h.d R S + (h.d P R + h.d Q S) := by
  rw [add_comm]
  exact dist_triangle4_right (h.map P) (h.map Q) (h.map R) (h.map S)

lemma spin_aux_bound (P : Obj E B M) {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    h.d (atom hx) (atom hy) ≤ (h.spin_reach P).auxD x y + (h.d 0 P + h.d 0 P) := by
  rw [auxD_atom _ hx hy, h.d_spin]
  have k := h.d_triangle4 (ten (0 : Obj E B M) (atom hx)) (ten (0 : Obj E B M) (atom hy))
    (ten P (atom hx)) (ten P (atom hy))
  rw [h.d_tail, h.d_tail, ← origin, h.d_head] at k
  exact k

lemma orbit_aux (hv : v ∈ orbit E) : Aux E h.auxD := by
  refine ⟨fun _ _ => d_nonneg .., h.quad_d, ?_⟩
  obtain ⟨_, _, P, rfl⟩ := hv
  let h₀ := reach_first E
  refine ⟨h₀.d 0 P + h₀.d 0 P, add_nonneg (h₀.d_nonneg ..) (h₀.d_nonneg ..),
    fun _ _ _ _ hx hy => ?_⟩
  rw [rawHalf_eq hx hy]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (h₀.d_nonneg ..) (h₀.spin_aux_bound P hx hy) _) (by norm_num)

/-! ## Single-pair approximation -/

/-- For one pair, a single sequence from the orbit approximates the fee at every
real threshold. The space of continuous fee functions is metrizable even though
we have no countability assumption on the set of objects. -/
lemma fee_approx_seq (P Q : Obj E A L) (h : Reach v) :
    ∃ f : ℕ → orbit E, ∀ t : ℝ,
      Tendsto (fun n => fee (f n).val P Q t) atTop (𝓝 (fee v P Q t)) := by
  -- The common Lipschitz bound in the threshold gives joint continuity.
  let F : C(closure (orbit E) × ℝ, ℝ) := ⟨fun p => fee p.1.val P Q p.2, by
    refine continuous_prod_of_continuous_lipschitzWith' _ 2 ?_ ?_
    · intro w
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      simpa only [Real.dist_eq, NNReal.coe_ofNat] using (Reach.fee_slope w.property P Q s t)
    · intro t
      exact (continuous_fee P Q t).comp continuous_subtype_val⟩
  let i : orbit E → closure (orbit E) := inclusion subset_closure
  have hi : DenseRange i := (denseRange_inclusion_iff _).mpr subset_rfl
  have hc : F.curry ⟨v, h⟩ ∈ closure (range (F.curry ∘ i)) := by
    rw [range_comp]
    exact image_closure_subset_closure_image F.curry.continuous ⟨_, hi ⟨v, h⟩, rfl⟩
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.mp hc
  choose f hf using hu
  have k : Tendsto (fun n => F.curry (i (f n))) atTop (𝓝 (F.curry ⟨v, h⟩)) :=
    lim.congr fun n => (hf n).symm
  exact ⟨f, fun t => ((continuous_eval_const t).tendsto _).comp k⟩

include h

/-- Approximation by an auxiliary distance on any given pair. -/
lemma approx {x y : X A L} (hx : E.Gen x) (hy : E.Gen y)
    {r} (hr : h.d (atom hx) (atom hy) ^ 2 / 2 < r) :
    ∃ d, Aux E d ∧ d x y ^ 2 / 2 < r := by
  let P := atom hx
  let Q := atom hy
  obtain ⟨f, k⟩ := fee_approx_seq P Q h
  have hf' : ∀ n, Reach (f n).val := fun n => subset_closure (f n).property
  have lim : Tendsto (fun n => (hf' n).d P Q ^ 2) atTop (𝓝 (h.d P Q ^ 2)) := by
    simp only [d_sq]
    apply Tendsto.const_mul
    refine tendsto_integral_of_dominated_convergence (fee (firstVal E) P Q)
      (fun n => ((hf' n).integrable P Q).aestronglyMeasurable)
      ((reach_first E).integrable ..) ?_ (Eventually.of_forall k)
    exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((hf' n).fee_nonneg ..)]
      exact (hf' n).fee_atom_le ..
  obtain ⟨n,hn⟩ := ((lim.div_const 2).eventually (gt_mem_nhds hr)).exists
  refine ⟨(hf' n).auxD, (hf' n).orbit_aux (f n).property, ?_⟩
  rw [auxD_atom _ hx hy]
  exact hn

end Reach
end OAI.NumberTheory.BSD.RADCOM.PP
