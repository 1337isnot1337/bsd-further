/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Global
public import OAI.NumberTheory.RankCircuits.XL.North.Full
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion

/-! Realising the complex numbers as an algebraic closure of a
completed unramified field.

Keep the isomorphism with the relative algebraic closure in the completion.
Its inverse transports both the local embedding and the local Galois action to ℂ. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

open UniformSpace

private abbrev Cap := Completion (QL p)
private abbrev i := algebraMap (QL p) (Cap p)

private lemma dense_i : DenseRange (i p) := Completion.denseRange_coe

private local instance : IsUltrametricDist (Cap p) := IsUltrametricDist.of_normedAlgebra (QL p)
private local instance : CharZero (Cap p) := (RingHom.charZero_iff (i p).injective).mp inferInstance

private local instance : IsAlgClosed (Cap p) := by
  obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := QL p)
  let _ : NontriviallyNormedField (Cap p) :=
    ⟨⟨i p x, hx.trans_eq (norm_algebraMap' (Cap p) x).symm⟩⟩
  exact IsAlgClosed.of_denseRange (dense_i p)

private abbrev tameFloor := IntermediateField.fixedField (inertia p)

private def waterline := (tameFloor p).toSubfield.map (i p)

private def Dew : Subfield (Cap p) := (waterline p).topologicalClosure

private lemma dew_closed : IsClosed (Dew p : Set (Cap p)) := isClosed_closure

private lemma dew_i {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : i p x ∈ Dew p :=
  subset_closure (s := (waterline p : Set (Cap p))) ⟨x,(IntermediateField.mem_fixedField_iff ..).mpr h,rfl⟩

private lemma alg_i (x : QL p) : IsAlgebraic (Dew p) (i p x) := by
  let j := ((i p).comp (algebraMap ℚ_[p] (QL p))).codRestrict (Dew p)
    (fun a => dew_i p fun g _ => g.commutes a)
  exact IsAlgebraic.ringHom_of_comp_eq j (i p) (Algebra.IsAlgebraic.isAlgebraic x) j.injective
    (RingHom.ext fun _ => rfl)

open Cardinal

private lemma arch_iso {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (h : #K = 𝔠) (j : QB →+* K) :
    ∃ e : ℂ ≃ₐ[ℚ] K, ∀ x : QB, e (arch x) = j x := by
  let := j.toAlgebra
  obtain ⟨e⟩ := sky_isomorphism h
  obtain ⟨s,hs⟩ := surjective_resC (e.symm.restrictNormal QB)
  refine ⟨s.trans e, fun x => ?_⟩
  rw [AlgEquiv.trans_apply, ← arch_resC, hs, e.symm.restrictNormal_commutes, e.apply_symm_apply]
  rfl

private abbrev L := algebraicClosure (Dew p) (Cap p)

private def localEmbedding : QL p →+* L p :=
  (i p).codRestrict (L p) (fun x => mem_algebraicClosure_iff.mpr (alg_i p x))

private lemma exists_model :
    ∃ e : ℂ ≃ₐ[ℚ] L p, ∀ x : QB, e (arch x) = localEmbedding p (via p x) := by
  have hL : #↥(L p) = 𝔠 := by
    have ub := mk_closure_le_pow _ (dense_i p)
    rw [mk_QL, continuum_power_aleph0] at ub
    refine le_antisymm ((mk_le_of_injective Subtype.val_injective).trans ub) ?_
    rw [← mk_QL p]
    exact mk_le_of_injective (localEmbedding p).injective
  have : IsAlgClosed (L p) := IsAlgClosure.isAlgClosed (Dew p)
  exact arch_iso hL ((localEmbedding p).comp (via p))

private def model : ℂ ≃ₐ[ℚ] L p := (exists_model p).choose

private def into : ℂ →+* Cap p :=
  (algebraMap (L p) (Cap p)).comp (model p).toAlgHom.toRingHom

private lemma alg_into (x : ℂ) : IsAlgebraic (Dew p) (into p x) :=
  mem_algebraicClosure_iff.mp (model p x).2

/--
Inclusion of the local algebraic closure in the larger field.
Works with arch; not inverse to beam.
-/
def pour : QL p →+* ℂ := (model p).symm.toAlgHom.toRingHom.comp (localEmbedding p)

private lemma into_pour (x : QL p) : into p (pour p x) = i p x :=
  congrArg Subtype.val ((model p).apply_symm_apply (localEmbedding p x))

lemma pour_via (x : QB) : pour p (via p x) = arch x :=
  (model p).symm_apply_eq.mpr ((exists_model p).choose_spec x).symm

def v : AbsoluteValue ℂ ℝ := (NormedField.toAbsoluteValue (Cap p)).comp (into p).injective

private lemma v_eq (x : ℂ) : v p x = ‖into p x‖ := by rfl

lemma v_nonarch : IsNonarchimedean (v p) := by
  intro x y
  rw [v_eq, v_eq, v_eq, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma v_pour (x : QL p) : v p (pour p x) = ‖x‖ := by
  rw [v_eq, into_pour]
  exact norm_algebraMap' _ x

lemma v_arch (x : QB) : v p (arch x) = ‖via p x‖ := by rw [← pour_via p, v_pour]

lemma approx (x : ℂ) {ε : ℝ} (he : 0 < ε) : ∃ y, v p (x - pour p y) < ε := by
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp (dense_i p) (into p x) ε he
  exact ⟨y, by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩

/-- Complete unramified base field. -/
def snow : Subfield ℂ := (Dew p).comap (into p)

private lemma snow_mem (x : ℂ) : x ∈ snow p ↔ into p x ∈ Dew p := Iff.rfl

lemma pour_mem_snow {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : pour p x ∈ snow p := by
  rw [snow_mem, into_pour]
  exact dew_i p h

lemma approx_snow {x : ℂ} (hx : x ∈ snow p) {ε : ℝ} (he : 0 < ε) :
    ∃ y : QL p, (∀ g ∈ inertia p, g y = y) ∧ v p (x - pour p y) < ε := by
  change into p x ∈ closure (waterline p : Set (Cap p)) at hx
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx ε he
  exact ⟨y, (IntermediateField.mem_fixedField_iff (inertia p) y).mp hy,
    by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩

private def toDew : snow p →+* Dew p :=
  ((into p).comp (snow p).subtype).codRestrict (Dew p) (fun x => x.2)

private lemma toDew_surjective : Surjective (toDew p) := by
  rintro ⟨y, hy⟩
  let a := algebraMap (Dew p) (L p) ⟨y, hy⟩
  obtain ⟨z, hz⟩ := (model p).surjective a
  have he : into p z = y := congrArg Subtype.val hz
  exact ⟨⟨z, (snow_mem p z).mpr (he.symm ▸ hy)⟩, Subtype.ext he⟩

scoped instance : Algebra.IsAlgebraic (snow p) ℂ := by
  constructor
  intro x
  exact IsAlgebraic.of_ringHom_of_comp_eq (toDew p) (into p) (alg_into p x)
    (toDew_surjective p) (into p).injective (RingHom.ext (fun _ => rfl))

abbrev Complete := Total (v p)

lemma complete_snow : letI := (v p).toNormedField; CompleteSpace (snow p) := by
  let := (v p).toNormedField
  have h : Isometry (toDew p) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    rfl
  exact (h.isUniformInducing.completeSpace_congr (toDew_surjective p)).mpr
    (dew_closed p).completeSpace_coe

/- The action on the completion preserves the unramified base and therefore
its relative algebraic closure. -/
private def climb (g : GLoc p) : Cap p →+* Cap p :=
  Completion.mapRingHom g.toAlgHom.toRingHom (isometry_gloc g).continuous

private lemma climb_i (g : GLoc p) (x : QL p) : climb p g (i p x) = i p (g x) :=
  Completion.mapRingHom_coe (f := g.toAlgHom.toRingHom) (isometry_gloc g).continuous x

private lemma climb_isometry (g : GLoc p) : Isometry (climb p g) :=
  Completion.isometry_mapRingHom (show Isometry g.toAlgHom.toRingHom from isometry_gloc g)

private lemma climb_dew (g : GLoc p) : Set.MapsTo (climb p g) (Dew p) (Dew p) := by
  suffices Set.MapsTo (climb p g) (waterline p) (waterline p) from
    this.closure (climb_isometry p g).continuous
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨g x, (IntermediateField.mem_fixedField_iff ..).mpr fun t ht => ?_,
    (climb_i p g x).symm⟩
  have e := (IntermediateField.mem_fixedField_iff (inertia p) x).mp hx _
    (Subgroup.Normal.conj_mem' (H := inertia p) (by infer_instance) _ ht g)
  simpa using congrArg g e

private def onModel (g : GLoc p) : ℂ →+* L p := by
  let j := ((climb p g).comp (Dew p).subtype).codRestrict (Dew p)
    (fun x => climb_dew p g x.2)
  have stable (x : ℂ) : climb p g (into p x) ∈ L p :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.ringHom_of_comp_eq j (climb p g)
      (alg_into p x) j.injective (RingHom.ext fun _ => rfl))
  exact ((climb p g).comp (into p)).codRestrict (L p) stable

private def liftAction (g : GLoc p) : ℂ →ₐ[ℚ] ℂ :=
  (model p).symm.toAlgHom.comp { onModel p g with commutes' := fun r => by simp }

private lemma into_liftAction (g : GLoc p) (x : ℂ) :
    into p (liftAction p g x) = climb p g (into p x) :=
  congrArg Subtype.val ((model p).apply_symm_apply (onModel p g x))

/-- Transport the action on the completion through the chosen field isomorphism. -/
def rise : GLoc p →* Gal(ℂ/ℚ) := by
  let r : GLoc p →* (ℂ →ₐ[ℚ] ℂ) :=
    { toFun := liftAction p
      map_one' := by
        ext x
        apply (into p).injective
        rw [into_liftAction]
        exact DFunLike.congr_fun (Completion.mapRingHom_id (α := QL p)) (into p x)
      map_mul' := by
        intro g h
        ext x
        apply (into p).injective
        change into p (liftAction p (g * h) x) = into p (liftAction p g (liftAction p h x))
        rw [into_liftAction, into_liftAction, into_liftAction]
        exact DFunLike.congr_fun (Completion.mapRingHom_comp
          (g := g.toAlgHom.toRingHom) (f := h.toAlgHom.toRingHom)
          (isometry_gloc g).continuous (isometry_gloc h).continuous).symm (into p x) }
  exact (AlgEquiv.algHomUnitsEquiv ℚ ℂ).toMonoidHom.comp r.toHomUnits

private lemma into_rise (g : GLoc p) (x : ℂ) :
    into p (rise p g x) = climb p g (into p x) := into_liftAction p g x

lemma rise_pour (g : GLoc p) (x : QL p) : rise p g (pour p x) = pour p (g x) := by
  apply (into p).injective
  rw [into_rise, into_pour, into_pour, climb_i]

lemma v_rise (g : GLoc p) (x : ℂ) : v p (rise p g x) = v p x := by
  rw [v_eq, v_eq, into_rise]
  simpa using (climb_isometry p g).dist_eq (into p x) 0

lemma rise_mem_snow (g : GLoc p) {x : ℂ} (hx : x ∈ snow p) : rise p g x ∈ snow p := by
  rw [snow_mem, into_rise]
  exact climb_dew p g hx
