/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Wave
public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import OAI.NumberTheory.RankCircuits.XL.Auto.Adeles

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Auto Module

abbrev Tide (p : Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M] := Wave ℤ_[p] (QL p) M

namespace Wave

variable {p : Primes} {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

instance : Module ℤ_[p] (Tide p M) := deck
instance : IsScalarTower ℤ_[p] (QL p) (Tide p M) := tower

theorem ink_smul (x : Tide p M) (a : ℤ_[p]) : algebraMap _ (QL p) a • x = a • x :=
  algebraMap_smul _ _ _

section
variable (G : Type) [Monoid G] [DistribMulAction G M] [SMulCommClass G ℤ_[p] M]

@[implicit_reducible]
def liftAction : DistribMulAction G (Tide p M) where
  smul g x := act (QL p) (DistribSMul.toLinearMap ℤ_[p] M g) x
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add _ _ _

end

section
variable [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M]
instance : DistribMulAction GA (Tide p M) := liftAction GA
instance : SMulCommClass GA (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩

@[simp] lemma ga_apply (g : GA) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

section
variable [DistribMulAction GQ M] [SMulCommClass GQ ℤ_[p] M]
instance : DistribMulAction GQ (Tide p M) := liftAction GQ
instance : SMulCommClass GQ (QL p) (Tide p M) := ⟨fun _ _ _ => rfl⟩

@[simp] lemma gq_apply (g : GQ) (x : Tide p M) (z) : (g • x) z = g • x z := rfl
end

variable
  [DistribMulAction GA M] [SMulCommClass GA ℤ_[p] M] [DistribMulAction GQ M]
  [SMulCommClass GQ ℤ_[p] M] [SMulCommClass GQ GA M]

instance : SMulCommClass GQ GA (Tide p M) := ⟨fun _ _ _ => ext fun _ => smul_comm _ _ _⟩
instance : SMulCommClass GA GQ (Tide p M) := .symm _ _ _
