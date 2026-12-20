/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Compare

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory
open scoped Classical

instance (K : Type) [Field K] : (Tariff.cold K).Full := ⟨False.elim⟩

section Kv

variable {K : Type} [Field K] [NumberField K]

/-- Embed into local coefficients. -/
abbrev emb (v : Place K) : K →+* Kv v := (big v).emb

/-- Tariff at a place. -/
abbrev localTariff (v : Place K) {t : ℝ} (ht : 0 < t) : Tariff (Kv v) := (big v).tariff ht

@[simp] lemma norm_emb (v : Place K) (x : K) : ‖emb v x‖ = v.abv x := (big v).isom _

@[simp] lemma localTariff_abv (v : Place K) {t : ℝ} (ht : 0 < t) (x : Kv v) :
    (localTariff v ht).abv x = ‖x‖ := rfl

@[simp] lemma localTariff_arch (v : Place K) {t : ℝ} (ht : 0 < t) :
    (localTariff v ht).arch ↔ v.IsInf := Iff.rfl

@[simp] lemma localTariff_lam (v : Place K) {t : ℝ} (ht : 0 < t) :
    (localTariff v ht).lam = t := rfl

instance (v : Place K) {t : ℝ} (ht : 0 < t) : (localTariff v ht).Full := by
  constructor
  rw [localTariff_arch]
  cases v with
  | fin v => simp
  | inf v => exact fun _ => ⟨.refl ℂ, fun _ => rfl⟩

instance (v : Place K) : CharZero (Kv v) where
  cast_injective m n h := by
    simpa using (emb v).injective (a₁ := (m : K)) (a₂ := (n : K)) (by simpa)

instance (v : Place K) : IsAlgClosed (Kv v) := by
  cases v with
  | fin v => exact inferInstanceAs (IsAlgClosed (AlgebraicClosure v.place.Completion))
  | inf v => exact inferInstanceAs (IsAlgClosed ℂ)

instance (v : FinPlace K) : IsUltrametricDist (Kv (.fin v)) :=
  (big v.place).ultra (by simp)

instance (v : FinPlace K) : NormedAlgebra (Place.fin v).Completion (Kv (.fin v)) :=
  spectralNorm.normedAlgebra (Place.fin v).Completion (AlgebraicClosure (Place.fin v).Completion)

lemma emb_fin (v : FinPlace K) :
    emb (.fin v) = (algebraMap (Place.fin v).Completion (Kv (.fin v))).comp (algebraMap K _) :=
  rfl

instance (v : FinPlace K) : Algebra.IsAlgebraic (Place.fin v).Completion (Kv (.fin v)) :=
  inferInstanceAs (Algebra.IsAlgebraic v.place.Completion (AlgebraicClosure v.place.Completion))

end Kv

end OAI.NumberTheory.HeckeWeil.T
