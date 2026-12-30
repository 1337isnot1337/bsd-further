/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Pile
import OAI.NumberTheory.RankCircuits.XL.Gal.Still

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

variable (D : Dust p M)

variable {x y : G p → M}

lemma Bare.sub {D : Dust p M} (hx : D.Bare x) (hy : D.Bare y) : D.Bare (x-y) :=
  ⟨hx.1.sub hy.1, fun h => by rw [Pi.sub_apply,hx.2,hy.2,sub_self]⟩

/-- A bare cocycle is determined by its sum over the Frobenius translate
of a set of representatives for inertia modulo `D.L.H`. -/
lemma thin_bare [Finite M] : Thin p (finrank (F p) M) (Subtype D.Bare) := by
  let : NeZero D.L.e := ⟨D.L.ne⟩
  have cancel (a : M) (h : ∑ _i : ZMod D.L.e, a = 0) : a = 0 := by
    have en : (D.L.e : F p) ≠ 0 := fun e => D.L.tame ((CharP.cast_eq_zero_iff _ _ _).mp e)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul (F p)] at h
    exact (smul_eq_zero.mp h).resolve_left en
  obtain ⟨t, ht, perm⟩ := D.L.tame_representatives
  let f := frob p
  refine (thin_module p M).inj (fun x => ∑ i, x.val (f * t i)) ?_
  intro x y eq
  let z := x.val - y.val
  have hz : D.Bare z := x.property.sub y.property
  have total : ∑ i, z (f * t i) = 0 := by
    simp only [z, Pi.sub_apply, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr eq
  -- Inertia permutes the translated cosets. The cocycle law adds e copies of z g.
  have hi (g) (hg : g ∈ inertia p) : z g = 0 := by
    obtain ⟨σ, hσ⟩ := perm _ (Subgroup.Normal.conj_mem' inferInstance g hg f)
    have sum : ∑ i, (z g + D.act g (z (f * t i))) = ∑ i, z (f * t i) := by
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      obtain ⟨k, hk⟩ := hσ i
      have step : g * (f * t i) = f * t (σ i) * k.val := by
        rw [mul_assoc f, ← hk]
        simp only [mul_assoc, mul_inv_cancel_left]
      rw [← hz.1.law, step, hz.1.law, hz.2, map_zero, add_zero]
    rw [Finset.sum_add_distrib, ← map_sum, total, map_zero, add_zero] at sum
    exact cancel _ sum
  have hf : z f = 0 := by
    have ht0 (i) : z (t i) = 0 := hi _ (ht i)
    apply cancel
    simpa only [hz.1.law f, ht0, map_zero, add_zero] using total
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hc : IsClosed {g | z g = 0} := isOpen_compl_iff.mp (hz.1.locally ({0}ᶜ))
  refine funext (Gal.Still.gloc_ind (fun g => z g = 0)
    (fun g hg => hi g (wild_le_inertia p hg)) (hi _ (tau_mem p)) hf hc ?_)
  intro g h hg hh
  rw [hz.1.law, hg, hh, map_zero, add_zero]

variable [Finite M]

/-- Dimension upper bound, by tracing Kummer grades. -/
theorem count {h : ℕ} (top : Thin p h (Subtype D.Top))
    : Thin p (h + 2 * finrank (F p) M) (Subtype D.Fleck) := by
  rw [two_mul]
  exact D.pay_all D.thin_bare top

theorem count_no_top (h : ∀ z, D.Top z → z = 0)
    : Thin p (2 * finrank (F p) M) (Subtype D.Fleck) := by
  have : Subsingleton (Subtype D.Top) :=
    ⟨fun x y => Subtype.ext ((h _ x.property).trans (h _ y.property).symm)⟩
  rw [← zero_add (2 * _)]
  exact D.count (thin_zero ..)

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
