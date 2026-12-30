/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.ShaFiniteness.Thermal.Purity.Window

/-!
## Collision

Transfer one prediction error to the other label. At a fresh index the
local distance between their signals equals the original L¹ distance
scaled by that label’s mass.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma signal_fresh {I} (f : r.Early n I) (i j) :
    localErr (r.ν (some i)) (r.signal n i) (r.signal n j) I =
      I.d (r.ν (some i)) * d1 (D.probe (some i)) (D.probe (some j)) := by
  rw [← integral_dist_cut, ← integral_const_mul, localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z => f.d1 (some i)
    (D.probe_lives (some i) z) (D.probe_lives (some j) z))

include r in
theorem collision [Nonempty ι] :
    ∃ i j, i ≠ j ∧ dist (D.probe (some i)) (D.probe (some j)) ≤ 1 / p.P^6 := by
  obtain ⟨i,j,ne,I,k,f,hi,hj,b,hb,eq,t⟩ := r.window
  have hp := p.P_pos
  have m := ((r.price_budget k j).nn I).trans_lt hj
  -- Scale the first valuation by b so the two masses agree on I.
  have change := localErr_change (r.ν (some i)) I
    (r.model_box k (steps p)) (r.signal_box k j) (r.ν (some j))
    (b := b) (c := 1) (e := 2 * δ p * I.d (r.ν (some j))) (by simpa using t)
  rw [div_one] at change
  have e : d1 (D.probe (some i)) (D.probe (some j)) ≤ 2 / p.P^20 + 8 * M p * δ p := by
    apply le_of_mul_le_mul_left _ m
    conv_lhs => rw [← eq, mul_assoc, ← r.signal_fresh k f]
    apply (mul_le_mul_of_nonneg_left (localErr_triangle _ _ (r.predictor k) _ _) hb.le).trans
    rw [localErr_comm _ (r.signal k i), mul_add]
    apply (add_le_add le_rfl change).trans
    unfold price at hi hj
    rw [← lt_div_iff₀' (pow_pos hp _)] at hi hj
    linear_combination b * hi + hj + (1 / p.P^20) * eq
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.probe_bound _) (D.probe_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  mcash only [thermal_size p] unfold [M, δ]

end Frame

universe u

/-- Thermal packing rigorously, as used by the edge argument. -/
theorem packing : Packing.{u} where
  collision D h := (D.frame h).some.collision

end OAI.NumberTheory.ShaFiniteness.Thermal
