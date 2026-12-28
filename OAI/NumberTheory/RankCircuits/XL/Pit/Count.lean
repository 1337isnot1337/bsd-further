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

def spring := 1 - D.act (tau p)

/-- Sum the cocycle law over the tame quotient, whose order is invertible in `F p`. -/
lemma range_spring (hx : D.Bare x) : x (tau p) ∈ D.spring.range := by
  letI : NeZero D.L.e := ⟨D.L.ne⟩
  obtain ⟨t, ht⟩ := D.L.tame_representatives
  obtain ⟨σ, hσ⟩ := ht _ (tau_mem p)
  let s := ∑ i, x (t i)
  have he : (D.L.e : F p) • x (tau p) = D.spring s := by
    change _ = s - D.act (tau p) s
    rw [eq_sub_iff_add_eq]
    have sum : ∑ i, (x (tau p) + D.act (tau p) (x (t i))) = s := by
      unfold s
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      obtain ⟨k, hk⟩ := hσ i
      rw [← hx.1.law, hk, hx.1.law, hx.2, map_zero, add_zero]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      ← map_sum, Nat.cast_smul_eq_nsmul] using sum
  have en : (D.L.e : F p) ≠ 0 := fun e => D.L.tame ((CharP.cast_eq_zero_iff _ _ _).mp e)
  refine ⟨(D.L.e : F p)⁻¹ • s, ?_⟩
  rw [map_smul, ← he, inv_smul_smul₀ en]

lemma bare_zero (hx : D.Bare x) (ht : x (tau p) = 0) :
    x (frob p) ∈ D.spring.ker ∧ (x (frob p) = 0 → x = 0) := by
  have hw (g) (hg : g ∈ wild p) : x g = 0 := hx.2 ⟨_, D.L.wild_le hg⟩
  have hc : IsClosed {g | x g = 0} := isOpen_compl_iff.mp (hx.1.locally ({0}ᶜ))
  have hm (g h) (hg : x g = 0) (hh : x h = 0) : x (g * h) = 0 := by
    rw [hx.1.law, hg, hh, map_zero, add_zero]
  constructor
  · let f := frob p
    have hi := Gal.Still.inertia_ind (fun g => x g = 0) hw ht hc hm
    have hz : x (f⁻¹ * tau p * f) = 0 :=
      hi _ (Subgroup.Normal.conj_mem' inferInstance _ (tau_mem p) f)
    have := hx.1.law f (f⁻¹ * tau p * f)
    rw [hz, map_zero, add_zero, mul_assoc f⁻¹, mul_inv_cancel_left, hx.1.law, ht, zero_add] at this
    exact show x f - D.act (tau p) (x f) = 0 from sub_eq_zero.mpr this.symm
  · intro hf
    exact funext (Gal.Still.gloc_ind (fun g => x g = 0) hw ht hf hc hm)

variable [Finite M]

lemma thin_bare : Thin p (finrank (F p) M) (Subtype D.Bare) := by
  let Q (x : G p → M) := D.Bare x ∧ x (tau p) = 0
  have z {x y} (hx : D.Bare x) (hy : D.Bare y) (h : x (tau p) = y (tau p)) : Q (x-y) :=
    ⟨hx.sub hy, sub_eq_zero.mpr h⟩
  have hq : Thin p (finrank (F p) D.spring.ker) (Subtype Q) := by
    refine (thin_module p D.spring.ker).inj
      (fun x => ⟨_,(D.bare_zero x.property.1 x.property.2).1⟩) ?_
    intro x y he
    have h := z x.property.1 y.property.1 (x.property.2.trans y.property.2.symm)
    have hf : x.val (frob p) = y.val (frob p) := congrArg Subtype.val he
    exact Subtype.ext (sub_eq_zero.mp ((D.bare_zero h.1 h.2).2 (sub_eq_zero.mpr hf)))
  rw [← D.spring.finrank_range_add_finrank_ker]
  exact thin_step (thin_module p D.spring.range) hq
    (fun x => ⟨_,D.range_spring x.property⟩)
    (fun x y he => z x.property y.property (congrArg Subtype.val he))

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
