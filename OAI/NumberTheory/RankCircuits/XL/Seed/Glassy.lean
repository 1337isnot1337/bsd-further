/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Post

import OAI.NumberTheory.RankCircuits.XL.North.Current
import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter

def fr (p : Nat.Primes) : GQ := loc p (frob p)

def Glassy (K : Type) [Field K] (p : Nat.Primes) : Prop :=
  ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

def ClearSky (K : Type) [Field K] (S : Finset Nat.Primes) : Prop := ∀ p ∉ S, Glassy K p

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {p : Nat.Primes}

/-- If a subgroup N acts trivially and M is topologically generated
by N and τ, the M-orbit is already the orbit of the powers of τ. -/
lemma generated_orbit {N M : Subgroup (GLoc p)} {τ : GLoc p} (hτ : τ ∈ M)
    (gen : ∀ H : Subgroup (GLoc p), IsClosed (H : Set (GLoc p)) → N ≤ H → τ ∈ H → M ≤ H)
    (killed : ∀ g ∈ N, ∀ a : Emb K, loc p g • a = a) (a : Emb K) :
    MulAction.orbit (Subgroup.zpowers (loc p τ)) a = {b | ∃ g ∈ M, loc p g • a = b} := by
  let f := MulAction.toPermHom GQ (Emb K)
  let j := f.comp (loc p)
  let H := (Subgroup.zpowers (j τ)).comap j
  have contained : M ≤ H := by
    refine gen H ?_ ?_ (Subgroup.mem_zpowers _)
    · refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
      filter_upwards [eventually_all.mpr fun a : Emb K =>
        ((continuous_loc p).tendsto x).eventually (a.eventually_smul _)] with y hy
      change j y ∉ Subgroup.zpowers _
      rw [show j y = j x from Equiv.ext hy]
      exact hx
    · intro x hx
      change j x ∈ Subgroup.zpowers _
      rw [show j x = 1 from Equiv.ext (killed x hx)]
      exact one_mem _
  ext b : 1
  constructor
  · rintro ⟨⟨g,z,rfl⟩,rfl⟩
    exact ⟨_, M.zpow_mem hτ z, by rw [map_zpow]; rfl⟩
  · rintro ⟨g,m,rfl⟩
    obtain ⟨z,e⟩ : j g ∈ Subgroup.zpowers (f (loc p τ)) := contained m
    beta_reduce at e
    rw [← map_zpow] at e
    exact ⟨⟨_,z,rfl⟩,congrArg (fun u ↦ u a) e⟩

namespace Glassy

lemma below (h : Glassy L p) (i : K →+* L) : Glassy K p := by
  intro g hg a
  obtain ⟨a,rfl⟩ := a.extend i
  rw [← Emb.smul_comp, h g hg]

lemma e (h : Glassy K p) (v : V K) (hv : v.p = p) : v.e = 1 := by
  obtain ⟨a,rfl⟩ := send hv
  rw [← (post_spec p).inertia_count, show {b | ∃ g ∈ inertia p, loc p g • a = b} = {a} from
    Set.ext fun _ ↦ ⟨by rintro ⟨g,hg,rfl⟩; exact h g hg _, by
      rintro rfl; exact ⟨1, (inertia p).one_mem, by simp⟩⟩, Set.ncard_singleton]

lemma count (h : Glassy K p) (v : V K) (hv : v.p = p) :
    Set.ncard {a | post p a = v} = v.f := by
  rw [(post_spec p).count v hv,h.e v hv,one_mul]

lemma orbit (h : Glassy K p) (a : Emb K) :
    MulAction.orbit (Subgroup.zpowers (loc p (frob p))) a = {b | ∃ g, loc p g • a = b} := by
  simpa only [Subgroup.mem_top, true_and] using
    generated_orbit (N := inertia p) (M := ⊤) (τ := frob p) (Subgroup.mem_top _)
      (fun H hc hi hf => ((froben_frob p).generates H hc hi hf).ge) h a

lemma fiber (h : Glassy K p) (a b : Emb K) :
    post p a = post p b ↔ ∃ z : ℤ, fr p ^ z • a = b := by
  rw [(post_spec p).fiber]
  change b ∈ {b | ∃ g, loc p g • a = b} ↔ _
  rw [← h.orbit]
  constructor
  · rintro ⟨⟨g,z,rfl⟩,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,z,rfl⟩,rfl⟩

lemma period (h : Glassy K p) (a : Emb K) (n : ℕ) :
    fr p ^ n • a = a ↔ (post p a).f ∣ n := by
  have eq : MulAction.orbit (Subgroup.zpowers (fr p)) a = {b | post p b = post p a} := by
    rw [fr, h.orbit]
    exact Set.ext fun b => ((post_spec p).fiber a b).symm.trans eq_comm
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd,MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, eq,h.count _ (post_p ..)]

lemma fixes (h : Glassy K p) (a : Emb K) :
    fr p ^ (post p a).f • a = a :=
  (h.period ..).mpr dvd_rfl

lemma fixed (h : Glassy K p) (a : Emb K) :
    fr p • a = a ↔ (post p a).f = 1 := by
  simpa using h.period a 1

end Glassy

open IntermediateField in
lemma eventual_unit (x : QB) (hx : x ≠ 0) :
    ∀ᶠ p in cofinite, ‖via p x‖ = 1 := by
  let E := ℚ⟮x⟯
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let := NumberField.of_module_finite ℚ E
  let y : E := ⟨x,mem_adjoin_simple_self ℚ x⟩
  have ne : y ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  have : ∀ᶠ p in cofinite, p ∉ (divisor y).support.image V.p :=
    (Finset.finite_toSet _).compl_mem_cofinite
  refine this.mono fun p hp ↦ (post_unit p E.val.toRingHom ne).mp ?_
  exact of_not_not (fun h ↦ hp (Finset.mem_image.mpr
    ⟨_,Finsupp.mem_support_iff.mpr h,post_p ..⟩))

lemma glassy (K : Type) [Field K] [NumberField K] :
    ∀ᶠ p in cofinite, Glassy K p := by
  obtain ⟨x,h⟩ := Emb.generator K
  have ok (a : Emb K) : ∀ᶠ p in cofinite, ‖via p (a x)‖ ≤ 1 := by
    by_cases e : a x = 0
    · simp [e]
    · exact (eventual_unit _ e).mono fun _ ↦ le_of_eq
  have distinct (a b : Emb K) : ∀ᶠ p in cofinite, a ≠ b → ‖via p (a x-b x)‖ = 1 := by
    by_cases e : a = b
    · simp [e]
    · exact (eventual_unit _ (sub_ne_zero.mpr (h.ne e))).mono fun _ u _ ↦ u
  filter_upwards [eventually_all.mpr ok, eventually_all.mpr
    (fun a ↦ eventually_all.mpr (distinct a))] with p u v g hg a
  by_contra ne
  have := v _ _ ne
  rw [map_sub,Emb.smul_apply,via_loc] at this
  exact ((mem_inertia_iff p).mp hg _ (u a)).ne this

variable {S T : Finset Nat.Primes}

omit [NumberField K] in
lemma ClearSky.mono (h : ClearSky K S) (sub : S ⊆ T) : ClearSky K T :=
  fun p hp ↦ h p (mt (@sub _) hp)

lemma ClearSky.below (h : ClearSky L S) (i : K →+* L) : ClearSky K S :=
  fun p hp ↦ (h p hp).below i

lemma off_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ S : Finset α, ∀ a ∉ S, P a :=
  have f : Set.Finite {a | ¬P a} := h
  ⟨f.toFinset,fun _ ha ↦ of_not_not fun n ↦ ha (f.mem_toFinset.mpr n)⟩

lemma clears (K : Type) [Field K] [NumberField K] : ∃ S, ClearSky K S :=
  off_finset (glassy K)

end OAI.NumberTheory.RankCircuits.XL.Seed
