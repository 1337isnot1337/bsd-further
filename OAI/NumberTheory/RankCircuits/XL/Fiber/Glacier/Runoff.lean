/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

section Inert
omit [DistribMulAction GA M]

lemma Inert.sub (hx : Inert q x) (hy : Inert q y) : Inert q (x-y) := by
  intro t ht
  rw [smul_sub, hx _ ht, hy _ ht]

lemma Inert.localGal (hx : Inert q x) (u : GLoc q) : Inert q (loc q u • x) := by
  intro t ht
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  apply hx
  simpa [mul_assoc] using (inferInstance : (inertia q).Normal).conj_mem t ht u⁻¹

end Inert

lemma Inert.shift [SMulCommClass GA GQ M] (hx : Inert q x) (g : GA) :
    Inert q (g • x) := by intro t ht; rw [← smul_comm g, hx _ ht]

namespace Alt

lemma diff {g : GA} (e : evG q g = 1) (d : ∀ r, (evG r g).det = 1)
    (hx : Inert q x) : g • x - x ∈ Alt q M :=
  AddSubgroup.subset_closure ⟨g, e, d, x, hx, rfl⟩

/-- To contain `Alt`, a subgroup need only contain the generating differences. -/
lemma le (H : AddSubgroup M)
    (gen : ∀ (g : GA), evG q g = 1 → (∀ r, (evG r g).det = 1) →
      ∀ x, Inert q x → g • x - x ∈ H) :
    Alt q M ≤ H := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨g, e, d, x, hx, rfl⟩
  exact gen g e d x hx

lemma map {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (mem : x ∈ Alt q M) (f : F)
    (a : ∀ (g : GA) x, f (g • x) = g • f x)
    (b : ∀ (s : GQ) x, f (s • x) = s • f x) :
    f x ∈ Alt q N := by
  refine le ((Alt q N).comap (f : M →+ N)) ?_ mem
  intro g e d y hy
  change f (g • y - y) ∈ Alt q N
  rw [map_sub, a]
  apply diff e d
  intro t ht
  rw [← b, hy t ht]

variable [SMulCommClass GA GQ M]

lemma inert (mem : x ∈ Alt q M) : Inert q x := by
  intro t ht
  let σ := DistribSMul.toAddMonoidHom M (loc q t)
  refine le (σ.eqLocus (AddMonoidHom.id M)) ?_ mem
  intro g _ _ y hy
  exact ((hy.shift g).sub hy) t ht

lemma shift (mem : x ∈ Alt q M) (g : GA) : g • x ∈ Alt q M := by
  refine le ((Alt q M).comap (DistribSMul.toAddMonoidHom M g)) ?_ mem
  intro k e d y hy
  change g • (k • y - y) ∈ Alt q M
  have det (r) : (evG r (g * k * g⁻¹)).det = 1 := by simp [d]
  have h := diff (g := g * k * g⁻¹) (by simp [e]) det (hy.shift g)
  rw [← mul_smul, inv_mul_cancel_right, mul_smul] at h
  rwa [smul_sub]

lemma localGal (mem : x ∈ Alt q M) (u : GLoc q) :
    loc q u • x ∈ Alt q M := by
  refine le ((Alt q M).comap (DistribSMul.toAddMonoidHom M (loc q u))) ?_ mem
  intro k e d y hy
  change loc q u • (k • y - y) ∈ Alt q M
  rw [smul_sub, ← smul_comm k]
  exact diff e d (hy.localGal u)

end Alt

namespace Shallow

lemma zero : Shallow q (0 : M) :=
  ⟨(Alt q M).zero_mem, .zero⟩

lemma add (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x+y) :=
  ⟨(Alt q M).add_mem hx.alt hy.alt, hx.fixed.add hy.fixed⟩

lemma neg (hx : Shallow q x) : Shallow q (-x) :=
  ⟨(Alt q M).neg_mem hx.alt, hx.fixed.neg⟩

lemma sub (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x-y) :=
  ⟨(Alt q M).sub_mem hx.alt hy.alt, hx.fixed.sub hy.fixed⟩

variable (q M) in
def group : AddSubgroup M where
  carrier := {x | Shallow q x}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (hx : Shallow q x) (n : ℕ) : Shallow q (n • x) :=
  (group q M).nsmul_mem hx n

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    Shallow q (∑ i ∈ s, x i) :=
  (group q M).sum_mem hx

lemma away [SMulCommClass GA GQ M] (hx : Shallow q x)
    {g} (e : evG q g = 1) : Shallow q (g • x) :=
  ⟨Alt.shift hx.alt g, hx.fixed.shift_of_one e⟩

end Shallow

namespace Runoff

variable {f : M → M} (h : Runoff q f)
include h

/-- Runoff only needs to be additive on shallow vectors. -/
private def onShallow : Shallow.group q M →+ M :=
  AddMonoidHom.mk' (fun v : Shallow.group q M => f v) fun v w => h.add v.property w.property

lemma zero : f 0 = 0 := map_zero h.onShallow

lemma sub (hx : Shallow q x) (hy : Shallow q y) : f (x - y) = f x - f y :=
  map_sub h.onShallow ⟨x, hx⟩ ⟨y, hy⟩

lemma nsmul (n : ℕ) (hx : Shallow q x) : f (n • x) = n • f x :=
  map_nsmul h.onShallow n ⟨x, hx⟩

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  let v : s → Shallow.group q M := fun i => ⟨x i, hx i i.property⟩
  rw [← s.sum_attach x, ← s.sum_attach (fun i => f (x i))]
  change f (∑ i ∈ s.attach, (v i : M)) = _
  rw [← AddSubmonoidClass.coe_finsetSum]
  exact map_sum h.onShallow v s.attach

end Runoff
