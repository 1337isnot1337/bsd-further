/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized

/-!
# A complement to tail localization

The discarded submodule is spanned by vectors periodic under the Hecke
deviation at infinitely many primes. A localized sum of such vectors is
zero. At each step a cut fixes the sum and kills one summand.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
variable (p : Primes) (t : Primes → ℤ_[p])
variable
  {X Y : Type*} [AddCommGroup X] [DistribMulAction GA X] [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]
  [AddCommGroup Y] [DistribMulAction GA Y] [Module ℤ_[p] Y] [SMulCommClass GA ℤ_[p] Y]

def cutOp (q : Primes) (n : ℕ) : Module.End ℤ_[p] X := 1 - deviation p t q ^ n

lemma cutOp_apply (q : Primes) (n : ℕ) (x : X) :
    cutOp p t q n x = x - (deviation p t q ^ n) x := rfl

lemma cutOp_hec (q : Primes) (n : ℕ) (l : Primes) (x : X) :
    cutOp p t q n (Hec l x) = Hec l (cutOp p t q n x) := by
  rw [cutOp_apply,cutOp_apply,Hec_sub]
  exact congrArg _ (map_deviation_pow t (HecL l ℤ_[p]) (Hec_comm l q) n x).symm

/-- Return to the starting vector for arbitrarily large exponents at q. -/
def returnsAt (q : Primes) (x : X) : Prop :=
  ∃ᶠ n : ℕ in atTop, (deviation p t q ^ n) x = x

variable (X) in
/-- Span of vectors periodic at infinitely many primes. -/
def periodicSpan : Submodule ℤ_[p] X :=
  Submodule.span ℤ_[p] {x | ∃ᶠ q in cofinite, returnsAt p t q x}

variable {p t}

lemma returnsAt.map {q : Primes} {x : X} (h : returnsAt p t q x)
    {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y]
    (f : F) (hf : ∀ x, f (Hec q x) = Hec q (f x)) :
    returnsAt p t q (f x) := by
  apply Filter.Frequently.mono h
  intro n hn
  rw [← map_deviation_pow t f hf, hn]

-- Remove one periodic summand at a time. Allow a Hecke-equivariant map f
-- on the remaining sum, since each step applies a further cut to it.
private lemma periodicSum_zero {x : X} (hx : x ∈ periodicSpan p t X)
    (f : Module.End ℤ_[p] X) (hf : ∀ q y, f (Hec q y) = Hec q (f y))
    (h : Localized p t (f x)) : f x = 0 := by
  change x ∈ (periodicSpan p t X).toAddSubmonoid at hx
  unfold periodicSpan at hx
  rw [Submodule.span_eq_closure] at hx
  induction hx using AddSubmonoid.closure_induction_left generalizing f with
  | zero => exact map_zero f
  | add_left u hu y _ ih =>
    obtain ⟨r, _, z, hz, rfl⟩ := hu
    obtain ⟨q, hq, nil⟩ := (Filter.Frequently.and_eventually hz h).exists
    obtain ⟨n, ret, kill⟩ := (Filter.Frequently.and_eventually
      (returnsAt.map hq f (hf q)) nil.eventually).exists
    let C : Module.End ℤ_[p] X := cutOp p t q n
    have fixed : C (f (r • z + y)) = f (r • z + y) := by
      unfold C
      rw [cutOp_apply, kill, sub_zero]
    have zero : C (f z) = 0 := sub_eq_zero.mpr ret.symm
    have erase : C (f y) = f (r • z + y) := by
      calc
        C (f y) = C (f (r • z + y)) := by
          rw [map_add f, map_smul f, map_add C, map_smul C, zero, smul_zero, zero_add]
        _ = _ := fixed
    rw [← erase] at h ⊢
    refine ih (C.comp f) ?_ h
    intro l w
    exact (congrArg C (hf l w)).trans (cutOp_hec p t q n l (f w))

lemma local_disjoint_periodic :
    Disjoint (localSpace p t X) (periodicSpan p t X) := by
  apply Submodule.disjoint_def.mpr
  intro x h hx
  exact periodicSum_zero hx LinearMap.id (fun _ _ => rfl) h

lemma periodicSpan_map {x : X} (hx : x ∈ periodicSpan p t X)
    {F : Type*} [FunLike F X Y] [LinearMapClass F ℤ_[p] X Y] (f : F)
    (h : ∀ z, ∀ᶠ q in cofinite, returnsAt p t q z → returnsAt p t q (f z)) :
    f x ∈ periodicSpan p t Y := by
  have maps : Set.MapsTo (LinearMap.ofClass f : X →ₗ[ℤ_[p]] Y)
      {z | ∃ᶠ q in cofinite, returnsAt p t q z}
      {z | ∃ᶠ q in cofinite, returnsAt p t q z} := by
    intro z hz
    exact (Filter.Frequently.and_eventually hz (h z)).mono fun _ e => e.2 e.1
  exact maps.submoduleSpan hx

lemma periodicSpan_shift [AdSmooth X] {x : X} (hx : x ∈ periodicSpan p t X) (g : GA) :
    g • x ∈ periodicSpan p t X := by
  refine periodicSpan_map hx (DistribSMul.toLinearMap ℤ_[p] X g) ?_
  intro z
  filter_upwards [eventually_sph z, g.eventually_integral] with q hs hg
  intro ret
  apply Filter.Frequently.mono ret
  intro n hn
  change (deviation p t q ^ n) (g • z) = g • z
  rw [← hs.shift_deviation_pow t n g hg, hn]

end OAI.NumberTheory.RankCircuits.XL.Auto
