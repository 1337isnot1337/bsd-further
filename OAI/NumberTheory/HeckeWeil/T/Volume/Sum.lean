/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Share

/-!
# Volume of tagged sums
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open Filter
open scoped Classical

variable {K : Type} [Field K]

open Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane}
variable {J : ℝ}

variable {I : Type} {D : I → Type} [∀ i, Finite (D i)]
variable {g : ∀ i, Gen K (D i)}

open Shares Ctx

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

lemma net_sum [Nonempty (Σ i, D i)] (hg : ∀ i, (g i).Full)
    (he : Gen.tags t g = insert 0 (s : Set Plane)) (hJ : 0 < J) :
    P.net r (Gen.sum t g) J =
      docket r P g (per (Σ i, D i)) J (width (market r s (hub J)) - J) := by
  let i : I := (Classical.arbitrary (Σ i, D i)).1
  have e : J + C.c + (width (market r s (hub J)) - J) =
      width (market r s (hub J)) + C.c := by ring
  have hw : 0 < J + C.c + (width (market r s (hub J)) - J) := by
    rw [e]
    have h := market_low r s (hub J)
    rw [norm_hub, abs_of_pos hJ] at h
    exact add_pos_of_pos_of_nonneg (hJ.trans_le h) C.c_nonneg
  have b := P.sum_band r he (hub J)
    (fun _ => (J + C.c) * Real.log (per (Σ i, D i) i))
  rw [band_const, ← P.hub_coe r (full_sum hg t).tensor_ne_zero, per, Real.log_inv, mul_neg] at b
  rw [net, rent, sub_eq_add_neg, ← WithBot.coe_eq_coe, WithBot.coe_add, b,
    ← docket_eq _ _ hg (flat rfl) hw, e]
  refine soft_congr fun k => ?_
  rw [← band_const, per, Real.log_inv, mul_neg]
  rfl

lemma t_sum (hg : ∀ i, (g i).Full)
    (he : Gen.tags t g = insert 0 (s : Set Plane)) :
    P.total r (Gen.sum t g) = (∑ i, P.total r (g i)) +
      |r| * width (insert 0 s) / 2 *
        (Nat.card (Σ i, D i) * Gibbs.entropy (share D (per (Σ i, D i)))) := by
  cases isEmpty_or_nonempty (Σ i, D i)
  · have hem (i) : IsEmpty (D i) := ⟨fun x => isEmptyElim (⟨i, x⟩ : Σ i, D i)⟩
    simp [total]
  refine tendsto_nhds_unique ((P.net_lim r (full_sum hg t)).const_mul _)
    ((docket_total_lim _ P hg rfl (width_hub r (Finset.insert_nonempty ..))).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [P.net_sum r hg he hJ]
  rfl

end Price

namespace Law

variable (L : Law Site C) (r)
variable [Fintype I]

lemma t_sum (hg : ∀ i, (g i).Full)
    (he : Gen.tags t g = insert 0 (s : Set Plane)) :
    L.total r (Gen.sum t g) = (∑ i, L.total r (g i)) +
      |r| * width (insert 0 s) / 2 *
        (Nat.card (Σ i, D i) * Gibbs.entropy (share D (per (Σ i, D i)))) := by
  simp only [← L.avg_total, Price.t_sum r _ hg he, L.avg_add, L.const]
  rw [← avg_sum]

lemma t_sum_full (hg : ∀ i, (g i).Full) (ig : ∀ i, (g i).In s) :
    L.total r (Gen.sum s g) = (∑ i, L.total r (g i)) +
      |r| * width (insert 0 s) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i))) := by
  rw [L.t_sum r hg (tags_eq ig)]
  cases isEmpty_or_nonempty (Σ i, D i)
  · have hem (i) : IsEmpty (D i) := ⟨fun x => isEmptyElim (⟨i, x⟩ : Σ i, D i)⟩
    simp
  · rw [entropy_flat rfl]

end Law

end OAI.NumberTheory.HeckeWeil.T
