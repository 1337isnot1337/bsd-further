/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
public import OAI.NumberTheory.HeckeWeil.T.Parity.Correction
public import OAI.NumberTheory.HeckeWeil.T.Exact.Exists
public import OAI.NumberTheory.HeckeWeil.Flats.Spec
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

open NumberField InfinitePlace Completion

lemma big_dense [IsTotallyComplex K] (v : Place K) (hv : v.IsInf) :
    DenseRange (big v).emb := by
  cases v with
  | inf v =>
    change DenseRange v.embedding
    apply ((surjective_extensionEmbedding_of_isComplex
      (IsTotallyComplex.isComplex v)).denseRange.comp (denseRange_coe v)
      (isometry_extensionEmbedding v).continuous).mono
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (extensionEmbedding_coe v x).symm⟩
  | fin => simp [Place.IsInf] at hv

variable [Flats.API]
open Schanuel

lemma anchor [Nontrivial E] : ∃ H : ExactPrice E K, Anchor H := by
  apply anchor_exists
  obtain ⟨p, h⟩ := Flats.API.exists_price (Module.finrank ℝ E)
  refine ⟨p.pull (stdOrthonormalBasis ℝ E).repr, ?_⟩
  funext x y
  rw [TensorPrice.Price.d_pull, h]
  exact LinearIsometryEquiv.dist_map _ _ _

instance : TargetAPI where
  bigArithmeticPrices := by
    intro K _ _ _ E _ _ _ hE
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨H, h⟩ := anchor (E := E) (K := K)
    exact ⟨H, fun _ ht => h.thermal big ht big_dense⟩

end OAI.NumberTheory.HeckeWeil.T
