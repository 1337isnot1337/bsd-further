/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Galois.IsGaloisGroup

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Flight
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable (t : Flight K L)

lemma pow_d : t.σ ^ t.d = 1 := t.order ▸ pow_orderOf_eq_one _

@[simp] lemma σ_i (x : K) : t.σ (t.i x) = t.i x :=
  (t.fixed _).mpr ⟨_,rfl⟩

@[simp] lemma job_i (x : K) : t.job (t.i x) = t.i x := t.σ_i x

def deck (j : ℕ) : L →+* L := (t.σ ^ j).toRingHom

@[simp] lemma deck_zero : t.deck 0 = RingHom.id _ := by unfold deck; rw [pow_zero]; rfl
@[simp] lemma deck_one : t.deck 1 = t.job := by unfold deck; rw [pow_one]
@[simp] lemma deck_d : t.deck t.d = RingHom.id _ := by unfold deck; rw [t.pow_d]; rfl
lemma deck_add (m n : ℕ) : t.deck (m+n) = (t.deck m).comp (t.deck n) := by
  unfold deck; rw [pow_add]; rfl

lemma deck_iterate (j : ℕ) (x : L) : t.deck j x = t.job^[j] x :=
  congrFun (RingAut.coe_pow t.σ j) x

lemma job_d (x : L) : t.job^[t.d] x = x := by rw [← deck_iterate, deck_d]; rfl

@[simp] lemma deck_i (j : ℕ) (x : K) : t.deck j (t.i x) = t.i x := by
  rw [deck_iterate]
  exact Function.IsFixedPt.iterate (t.job_i x) j

@[simp] lemma comp_deck_comp (b : Emb L) (j : ℕ) :
    (b.comp (t.deck j)).comp t.i = b.comp t.i := Emb.ext fun x => by simp

lemma comp_deck_inj (b : Emb L) :
    Set.InjOn (fun j => b.comp (t.deck j)) (Finset.range t.d) := by
  intro i hi j hj e
  apply pow_injOn_Iio_orderOf (x:=t.σ) (by simpa [t.order] using hi) (by simpa [t.order] using hj)
  exact RingEquiv.ext fun x => b.injective (DFunLike.congr_fun e x)

/-- The degree of `L` over `K` equals the order of the generator. -/
private lemma relative_degree : letI := t.i.toAlgebra
    Module.finrank K L = t.d := by
  letI := t.i.toAlgebra
  let G := Subgroup.zpowers t.σ
  have : IsGaloisGroup G K L := {
    faithful := inferInstance
    commutes := ⟨fun g a x => by
      have ha : g • algebraMap K L a = algebraMap K L a :=
        smul_eq_self_of_mem_zpowers g.property (t.σ_i a)
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul', ha]⟩
    isInvariant := ⟨fun x hx => (t.fixed x).mp (hx ⟨t.σ, Subgroup.mem_zpowers _⟩)⟩
  }
  exact (IsGaloisGroup.card_eq_finrank G K L).symm.trans ((Nat.card_zpowers _).trans t.order)

lemma finrank : Module.finrank ℚ L = Module.finrank ℚ K * t.d := by
  letI := t.i.toAlgebra
  rw [← Module.finrank_mul_finrank ℚ K L, t.relative_degree]

lemma card_lifts (a : Emb K) : (lifts t.i a).card = t.d := by
  letI := t.i.toAlgebra
  letI := a.hom.toAlgebra
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  -- The lifts of a are precisely the K-algebra embeddings for this action on QB.
  let e : (L →ₐ[K] QB) ≃ ↥(lifts t.i a) :=
    { toFun b := ⟨b.toRingHom, (mem_lifts ..).mpr (Emb.ext b.commutes)⟩
      invFun b := { b.val.hom with
        commutes' := DFunLike.congr_fun ((mem_lifts ..).mp b.property) }
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, AlgHom.card, t.relative_degree]

lemma lifts_eq (b : Emb L) :
    lifts t.i (b.comp t.i) = (Finset.range t.d).image (fun j => b.comp (t.deck j)) := by
  -- The powers give distinct lifts and already account for the full degree.
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun j _ => (mem_lifts ..).mpr (t.comp_deck_comp b j)
  · apply le_of_eq
    rw [card_lifts, Finset.card_image_iff.mpr (t.comp_deck_inj b), Finset.card_range]

lemma comp_trans {b c : Emb L} (e : b.comp t.i = c.comp t.i) :
    ∃ j < t.d, b.comp (t.deck j) = c := by
  have hc : c ∈ lifts t.i (b.comp t.i) := (mem_lifts ..).mpr e.symm
  simpa only [lifts_eq, Finset.mem_image, Finset.mem_range] using hc

lemma i_N (x : L) : t.i (t.N x) = ∏ j ∈ Finset.range t.d, t.job^[j] x := by
  let b : Emb L := Classical.arbitrary _
  apply b.injective
  change b.comp t.i (normMap t.i x) = _
  rw [normMap_emb, t.lifts_eq, Finset.prod_image (t.comp_deck_inj b)]
  simp [deck_iterate]

lemma N_i (x : K) : t.N (t.i x) = x ^ t.d := by
  apply t.i.injective
  rw [i_N]
  simp_rw [← deck_iterate]; simp
