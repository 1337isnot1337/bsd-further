/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sight
public import OAI.NumberTheory.RankCircuits.XL.Pit.Falls
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Lock

variable (L : Lock p)

section vert

variable {R : Type} [AddCommGroup R] [Module ℤ_[p] R] [TopologicalSpace R]

lemma see_two {U V : Submodule ℤ_[p] R} (s : Sight U V)
    {x : Idx → R} (hx : ∀ i, x i ∈ U) :
    s.see (∑ i, x i) = ∑ i, s.see (x i) := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two,s.add (hx _) (hx _)]

variable [IsTopologicalAddGroup R] [ContinuousSMul ℤ_[p] R] [T2Space R]

/-- Readout kills χ-differences in a narrower band.
Subtract exact lifts to access it. -/
lemma kills_diff (U : Submodule ℤ_[p] R) {V W : Submodule ℤ_[p] R}
    (fg : U.FG) (span : ∀ x ∈ U, 𝔭 p • x ∈ V) (s : Sight V W)
    {y : G p → R} (cy : Continuous y) (hy : ∀ g, y g ∈ U)
    (pin : y (tau p) ∈ V)
    (law : ∀ g h, diff (χ p) y g h ∈ V) :
    L.readout (fun g h => s.see (diff (χ p) y g h)) = 0 := by
  choose b cb rb eb using fun i => (L.bh i).rise
  let z (g) := ∑ i, b i g • y (L.high i)
  have cz : Continuous z :=
    continuous_finsetSum _ (fun i _ => (cb i).smul continuous_const)
  have hz (g) : z g ∈ U := U.sum_mem (fun _ _ => U.smul_mem _ (hy _))
  have ez (g h) : diff (χ p) z g h = 0 := by
    rw [diff,sub_sub,sub_eq_zero]
    simp only [z,eb,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  have hsub (g) : (y-z) g ∈ V := by
    refine Sight.detect fg span (sub_mem (hy _) (hz _)) (fun t => ?_)
    rw [Pi.sub_apply,t.sub (hy _) (hz _), sub_eq_zero]
    have tt := t.tip (ω p) _ red_χ y cy hy law (fun _ => pin)
    refine (L.expand_high tt g).symm.trans ?_
    unfold z
    rw [see_two t (fun i => U.smul_mem _ (hy _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [t.scale _ (hy _),show 𝔯 p (b i g) = _ from rb i g,mul_comm]
    rfl
  refine LinearMap.mem_ker.mp (L.kills ?_)
  refine ⟨s.see ∘ (y-z), s.cont.comp_continuous (cy.sub cz) hsub, ?_⟩
  funext g h
  rw [delta, ← sub_zero (diff _ _ _ _), ← ez g h, ← diff_sub,s.bend _ hsub]
  rfl

end vert
end Lock
end OAI.NumberTheory.RankCircuits.XL.Pit
