/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Market

/-!
# Volume of tagged sums
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K]

open Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane}
variable {J : ℝ}

variable {I : Type} {D : I → Type} [∀ i, Finite (D i)]
variable {g : ∀ i, Gen K (D i)}

open Gibbs Ctx

namespace Price
variable (P : Price Site C) (r)

section
variable [Finite I]

omit [∀ i, Finite (D i)] in
lemma sum_diag (g : ∀ i, Gen K (D i)) (t : Finset Plane) (i j) x y
    (h : (Gen.sum t g).tensor (⟨i, x⟩, ⟨j, y⟩) ≠ 0) : i = j := by
  by_contra n; simp [Gen.sum, tensor, Matrix.blockDiagonal', n] at h

lemma sum_lots (g : ∀ i, Gen K (D i)) (t : Finset Plane) (a : Site)
    (w : (Σ i, D i) → ℝ) (i : I) :
    P.bLots r (Gen.sum t g) a w (Sigma.fst ∘ Prod.fst) i =
      P.band r (g i) a (w ∘ Sigma.mk i) := by
  symm
  refine P.sc_embed (fun x => (⟨i, x.1⟩, ⟨i, x.2⟩)) ?_ ?_ (fun _ _ => rfl) ?_ ?_
  · intro x y e
    exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).1).2)
      (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).2).2)
  · intro b x y
    refine and_congr (imp_congr_right fun _ => ?_) (forall_congr' fun _ =>
      imp_congr_right fun _ => (rel_sumView ..).symm)
    simp
  · intro; rw [Set.indicator_of_mem]; · simp [Gen.sum, tensor]
    rfl
  · rintro ⟨⟨k, x⟩, ⟨j, y⟩⟩ h
    replace h : k = i ∧ _ := (without_expected_type mem_of_indicator_ne h)
    obtain rfl := h.1
    obtain rfl := sum_diag _ _ _ _ _ _ h.2
    exact ⟨(x, y), rfl⟩

end

variable [Fintype I]

lemma sum_band (he : Gen.tags t g = insert 0 (s : Set Plane)) (a : Site)
    (w : (Σ i, D i) → ℝ) :
    P.band r (Gen.sum t g) a w =
      soft (width (market r s a) + C.c) (fun i => P.band r (g i) a (w ∘ Sigma.mk i)) := by
  have ig : (Gen.sum t g).In s := (supp_sumView g).trans he.le
  refine (P.lots_direct (market_ne ..) (market_supp ig r a) (sc_band ..)
    (T := (Gen.sum t g).tensor) (f := Sigma.fst ∘ Prod.fst) ?_).trans
      (soft_congr fun i => P.sum_lots ..)
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact row_hub r _ _ _
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  rintro ⟨⟨i, x⟩, ⟨k, y⟩⟩ ⟨⟨j, z⟩, ⟨l, u⟩⟩ h h' e
  obtain rfl := sum_diag _ _ _ _ _ _ h
  obtain rfl := sum_diag _ _ _ _ _ _ h'
  have ct : c ∈ Gen.tags t g := he.symm ▸ Finset.mem_insert.mp hc
  exact sumView_has g ct (e.2 _ rfl)

/-- Repeat each branch value once per row. Its soft maximum contributes exactly
the logarithmic cardinality of that branch at the current market width. -/
lemma net_sum [∀ i, Fintype (D i)] [Nonempty (Σ i, D i)] (hg : ∀ i, (g i).Full)
    (he : Gen.tags t g = insert 0 (s : Set Plane)) {d : ℝ}
    (hd : d = width (market r s (hub J)) - J) (hw : 0 < J + C.c + d) :
    P.net r (Gen.sum t g) J =
      Gibbs.mix (J + C.c + d) (uniform (Σ i, D i))
        (fun a => P.net r (g a.1) J - d * Real.log (Nat.card (D a.1))) +
      d * Real.log (Nat.card (Σ i, D i)) := by
  have e : J + C.c + d = width (market r s (hub J)) + C.c := by rw [hd]; ring
  rw [net, rent, sub_eq_iff_eq_add, add_assoc, ← add_mul, add_comm d,
    ← WithBot.coe_eq_coe, ← soft_uniform hw, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_sigma,
    P.hub_coe r (full_sum hg t).tensor_ne_zero, P.hub_band, P.sum_band r he,
    ← e]
  refine soft_congr fun i => ?_
  change P.band r (g i) (hub J) 0 = soft (J + C.c + d)
    (fun _ : D i => ↑(P.net r (g i) J - d * Real.log (Nat.card (D i))))
  cases isEmpty_or_nonempty (D i)
  · simp [band_empty]
  · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, ← WithBot.coe_add,
        ← Nat.card_eq_fintype_card, ← P.hub_band, ← P.hub_coe r (hg i).tensor_ne_zero]
    unfold net rent
    congr 1
    ring

lemma t_sum (hg : ∀ i, (g i).Full)
    {x : Plane} (he : Gen.tags t g = insert 0 (({x} : Finset Plane) : Set Plane)) :
    P.total r (Gen.sum t g) = (∑ i, P.total r (g i)) +
      |r| * width (insert 0 {x}) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i))) := by
  cases isEmpty_or_nonempty (Σ i, D i)
  · have hem (i) : IsEmpty (D i) := ⟨fun x => isEmptyElim (⟨i, x⟩ : Σ i, D i)⟩
    simp [total]
  let : ∀ i, Fintype (D i) := fun i => Fintype.ofFinite (D i)
  let d (J) := width (market r {x} (hub J)) - J
  let z := |r| * width (insert 0 {x}) / 2
  have hd : Tendsto d atTop (𝓝 z) := by
    have H := (((dist_cloud_lim r 0).add (dist_cloud_lim r x)).add_const
      (|r| * dist (0 : Plane) x)).div_const 2
    simp only [zero_add] at H
    unfold z
    rw [width_pair]
    refine H.congr fun J => ?_
    unfold d market zone
    rw [Finset.image_insert, Finset.image_singleton, width_triangle, dist_cloud,
      dist_comm (cloud r x) (hub J)]
    ring
  have hw : Tendsto (fun J => J + C.c + d J) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_add hd
  have lim := prob_uniform.expansion hw fun a : (Σ i, D i) =>
    (P.net_lim r (hg a.1)).sub (hd.mul_const (Real.log (Nat.card (D a.1))))
  have eq := tendsto_nhds_unique (P.net_lim r (full_sum hg t)) <|
    ((lim.add (hd.mul_const (Real.log (Nat.card (Σ i, D i))))).congr' (by
      filter_upwards [hw.eventually (eventually_gt_atTop 0)] with J hJ
      exact (P.net_sum r hg he (d := d J) rfl hJ).symm))
  have hn : (Nat.card (Σ i, D i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  unfold total
  rw [eq, mul_add, Finset.mul_sum]
  simp only [uniform, mul_inv_cancel_left₀ hn]
  rw [Fintype.sum_sigma]
  have collect (i : I) :
      (∑ _ : D i, (P.vol r (g i) - z * Real.log (Nat.card (D i)))) =
      Nat.card (D i) * P.vol r (g i) - z * (Nat.card (D i) * Real.log (Nat.card (D i))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    ring
  rw [Finset.sum_congr rfl (fun i _ => collect i), Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold z
  ring

end Price

namespace Law

variable (L : Law Site C) (r)
variable [Fintype I]

lemma t_sum_full (hg : ∀ i, (g i).Full) {x : Plane} (ig : ∀ i, (g i).In {x}) :
    L.total r (Gen.sum {x} g) = (∑ i, L.total r (g i)) +
      |r| * width (insert 0 {x}) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i))) := by
  exact L.price.t_sum r hg (tags_eq ig)

end Law

end OAI.NumberTheory.HeckeWeil.T
