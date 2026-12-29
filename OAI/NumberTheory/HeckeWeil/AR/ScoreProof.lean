/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.TileScore
public import OAI.NumberTheory.HeckeWeil.AR.Chain
public import OAI.NumberTheory.HeckeWeil.AR.CutProof

/-!
# Joint scores on maximal flats
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

/-- The pairing itself satisfies a layer formula. Just use the scores representing
a common maximal flat; use layers of the first score in the product. -/
private lemma layer_pair_eq (x y : X) :
    Integrable (layer (fun U => pair (ind U) y) x) ∧
    (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y := by
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, h⟩ := d.law zero_le_one
  have := h.finite
  let K (ω : X → ℝ) := Layers.ker (fun _ => ω y) (ω x)
  have j := Layers.integral_ker (ν := μ) (x := fun ω => ω x) (g := fun ω _ => ω y)
    (measurable_pi_apply x) ((measurable_pi_apply y).comp measurable_fst) (fun _ => continuous_const)
    (fun ω => Layers.ker_const_sign (ω x) (ω y)) (fun ω => by simp) (h.integrable_mul hx hy)
  have u t : layer (fun U => pair (ind U) y) x t = ∫ ω, K ω t ∂μ := by
    have a := d.cut_mem hx t
    have b := d.anchor_mem 1
    have s : ∀ᵐ ω ∂μ, (ω (ind (cut x t)) = 1) = (t ≤ ω x) := h.seen_cut hx t
    rw [layer, ind_top, ← one_mul (pair (ind _) y), ← one_mul (pair (anchor 1) y),
      ← h.integral_mul a hy, ← h.integral_mul b hy]
    split
    · rw [← integral_sub (h.integrable_mul a hy) (h.integrable_mul b hy)]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a, h.ae_anchor 1] with ω
      unfold K Layers.ker; grind
    · rw [sub_zero]
      apply integral_congr_ae
      filter_upwards [s, h.ae_ind a] with ω
      unfold K Layers.ker; grind
  rw [funext u]
  exact ⟨j.1, j.2.trans ((h.integral_mul hx hy).trans (one_mul _))⟩

/-- A flag belongs to the flat as soon as all its cut indicators do.
Pairing with each layer is additive on the flat. Integrate those equalities
to get the additivity criterion for adjoining the flag itself. -/
lemma MaxFlat.eq_supported {S : Set X} (h : MaxFlat S) : S = supported {U | ind U ∈ S} := by
  refine Subset.antisymm (fun _ hx t => h.cut_mem hx t) ?_
  intro z hz
  apply h.mem
  intro x hx y hy
  rw [Rotates, pair_comm _ z, pair_comm x z, pair_comm y z,
    ← (layer_pair_eq z (cadd x y)).2, ← (layer_pair_eq z x).2, ← (layer_pair_eq z y).2,
    ← integral_add (layer_pair_eq z x).1 (layer_pair_eq z y).1]
  apply integral_congr_ae
  filter_upwards with t
  have lin (U) (hu : ind U ∈ S) :
      pair (ind U) (cadd x y) = pair (ind U) x + pair (ind U) y := by
    rw [pair_comm, h.flat.linear hx hy hu, pair_comm x, pair_comm y]
  simp only [layer, lin _ (hz t), lin _ h.patch.top_mem]
  split <;> ring

lemma MaxFlat.of_cuts {S : Set X} (h : MaxFlat S) {x : X}
    (hx : ∀ t, ind (cut x t) ∈ S) : x ∈ S := by
  rw [h.eq_supported]
  exact hx

/-- Maximal flats carry scores. -/
lemma scores_scale {S : Set X} (h : MaxFlat S) {c} (hc : 0 ≤ c) : ∃ μ, ScoreLaw S μ c :=
  h.law hc

lemma MaxFlat.scores {S : Set X} (h : MaxFlat S) : ∃ μ, ScoreLaw S μ :=
  h.law zero_le_one

/-- Arbitrary two chains fit a maximal flat. -/
lemma chains_flat {C D : Set (Obj X)} (h : IsChain (· ≤ ·) C) (k : IsChain (· ≤ ·) D) :
    ∃ S : Set X, MaxFlat S ∧ (∀ U ∈ C, ind U ∈ S) ∧ (∀ U ∈ D, ind U ∈ S) := by
  obtain ⟨x, p⟩ := encode_chain h
  obtain ⟨y, q⟩ := encode_chain k
  obtain ⟨S, d, hx, hy⟩ := exists_maxFlat_pair x y
  exact ⟨S, d, fun U h => p U h ▸ d.cut_mem hx _, fun U h => q U h ▸ d.cut_mem hy _⟩

lemma integrable_layer_pair (x y : X) : Integrable (layer (fun U => pair (ind U) y) x) :=
  (layer_pair_eq x y).1

/-- Level formula for pairing. -/
lemma integral_layer_pair (x y : X) : (∫ t, layer (fun U => pair (ind U) y) x t) = pair x y :=
  (layer_pair_eq x y).2

end OAI.NumberTheory.HeckeWeil.AR
