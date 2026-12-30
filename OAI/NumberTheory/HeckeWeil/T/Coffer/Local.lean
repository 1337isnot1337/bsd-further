/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Local
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Places
public import OAI.NumberTheory.HeckeWeil.T.Norm.Scalar

/-!
# Column bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
open Tensor

variable {K : Type} [Field K] [NumberField K] [Ports K]

namespace Small
variable {t : FinPorts K} {x y : K} {a b : ℝ}

lemma mono (hx : Small t a x) (h : a ≤ b) : Small t b x :=
  le_trans hx (two_mono h)

lemma zero : Small t a (0 : K) := by
  rw [Small, map_zero]; positivity

lemma of_int (h : IsIntegral ℤ x) : Small t 0 x := by
  rw [Small, Real.rpow_zero]
  exact t.val.abv_le_one ⟨x, h⟩

lemma mul (hx : Small t a x) (hy : Small t b y) : Small t (a + b) (x * y) := by
  rw [Small, map_mul, two_add]
  exact mul_le_mul hx hy (t.val.abv.nonneg _) (by positivity)

lemma add (hx : Small t a x) (hy : Small t a y) : Small t a (x + y) :=
  (t.val.isNonarchimedean ..).trans (max_le hx hy)

lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, Small t a (f i)) :
    Small t a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) zero h

end Small

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or nonarch size) bound. -/
def Fits (t : Till K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | .inl t => ∀ x, Small t a (v x)
  | .inr σ => ∑ x, ‖σ.embedding (v x)‖ ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2

open OAI.NumberTheory.HeckeWeil.T (Tariff placeTariff)

namespace Fits

variable {t : Till K} {σ : NumberField.InfinitePlace K} {a b : ℝ} {v : X → K}

/-- The local bound is the sup norm bound at a finite place and the Euclidean
norm bound at an infinite place. The tariff scale does not affect this norm. -/
theorem iff_F : Fits t v a ↔ (placeTariff (listed t).val zero_lt_one).F v ≤ (2 : ℝ) ^ a := by
  rw [Tariff.F, Tariff.magnitude]
  cases t with
  | inl w =>
    have finite : ¬ (placeTariff (listed (.inl w)).val zero_lt_one).arch :=
      Arith.Place.not_isInf_fin _
    rw [ite_eq_right finite]
    change (∀ x, w.val.abv (v x) ≤ (2 : ℝ) ^ a) ↔ (⨆ x, w.val.abv (v x)) ≤ (2 : ℝ) ^ a
    exact ⟨fun h => Real.iSup_le h (by positivity), fun h x => (Finite.le_ciSup _ x).trans h⟩
  | inr σ =>
    have infinite : (placeTariff (listed (.inr σ)).val zero_lt_one).arch := rfl
    rw [ite_eq_left infinite, finsum_eq_sum_of_fintype, Real.sqrt_le_left (by positivity)]
    change Fits (.inr σ) v a ↔ ∑ x, σ (v x) ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2
    simp only [Fits, σ.norm_embedding_eq]

/-- Convert a base-two size bound to logged mass at any positive scale. -/
theorem iff_mass {r : ℝ} (hr : 0 < r) :
    Fits t v a ↔ (placeTariff (listed t).val hr).mass v ≤ ↑(r * a * Real.log 2) := by
  let C := placeTariff (listed t).val hr
  rw [iff_F, Tariff.mass, C.charge_le (C.F_nonneg _)]
  change C.F v ≤ _ ↔ C.F v ≤ Real.exp (r⁻¹ * (r * a * Real.log 2))
  rw [← mul_assoc, inv_mul_cancel_left₀ hr.ne', mul_comm a, Real.rpow_def_of_pos (by norm_num)]

theorem mono (h : Fits t v a) (e : a ≤ b) : Fits t v b :=
  iff_F.mpr ((iff_F.mp h).trans (two_mono e))

theorem comap (h : Fits t v a) (e : Y ≃ X) : Fits t (v ∘ e) a := by
  rw [iff_mass zero_lt_one, Tariff.mass_equiv]
  exact (iff_mass zero_lt_one).mp h

theorem entry (h : Fits (.inr σ) v a) (x) : ‖σ.embedding (v x)‖ ≤ (2 : ℝ) ^ a := by
  rw [σ.norm_embedding_eq]
  exact ((placeTariff (listed (.inr σ)).val zero_lt_one).le_F v x).trans (iff_F.mp h)

theorem prod {u : Y → K} (h : Fits t v a) (k : Fits t u b) : Fits t (tmul v u) (a + b) := by
  rw [iff_mass zero_lt_one, Tariff.mass_tmul, mul_add, add_mul, WithBot.coe_add]
  exact add_le_add ((iff_mass zero_lt_one).mp h) ((iff_mass zero_lt_one).mp k)

theorem pow (h : Fits t v a) (n : ℕ) : Fits t (tpow v n) (n * a) := by
  rw [iff_mass zero_lt_one, tpow, Tariff.mass_pi]
  refine (Finset.sum_le_sum fun _ _ => (iff_mass zero_lt_one).mp h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← WithBot.coe_nsmul,
    nsmul_eq_mul, one_mul, one_mul, mul_assoc]

end Fits

/-- A finite set of places admits a common size bound for any tensor. -/
theorem exists_fits (v : X → K) : ∃ a : ℝ, ∀ t, Fits t v a := by
  let size (t : Till K) := (placeTariff (listed t).val zero_lt_one).F v
  obtain ⟨t, ht⟩ := Finite.exists_max size
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (size t) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, fun w => Fits.iff_F.mpr ?_⟩
  rw [Real.rpow_natCast]
  exact (ht w).trans hn.le

theorem Fits.unit [Unique X] (t : Till K) : Fits t (fun _ : X => 1) 0 := by
  cases t with
  | inl => exact fun _ => Small.of_int isIntegral_one
  | inr => simp [Fits]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
