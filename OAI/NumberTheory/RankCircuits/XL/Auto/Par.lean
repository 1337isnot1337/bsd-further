/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Algebra.Group.Conj

public import OAI.NumberTheory.RankCircuits.XL.Auto.LoopLaw
public import OAI.NumberTheory.RankCircuits.XL.Auto.StrongRes

/-!
# Rigidity of parabolic characters upon restriction

Three fixed unipotents generate each congruence quotient of a principal
congruence subgroup. A constrained lower shift gives an ordered product
of four powers, with the first generator used twice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Filter

lemma GL2.exists_lower_isUnit_c_zmod {M : ℕ} [NeZero M] (g : GL2 (ZMod M)) :
    ∃ w : ZMod M, IsUnit (GL2.lower w * g).c :=
  g.exists_lower_isUnit_c_of_stable GL2.stable_of_finite

/-- Both lower parameters reduce to one. The two upper parameters then
vanish by comparing the diagonal entries modulo N. -/
lemma relative_factor_one {N M : ℕ} [NeZero M] (h : N ∣ M)
    (γ : SG) (hγ : sg (ZMod N) γ = 1) :
    ∃ w x y z : ℤ, (w : ZMod N) = 1 ∧ (x : ZMod N) = 0 ∧
      (y : ZMod N) = 1 ∧ (z : ZMod N) = 0 ∧
      GL2.lower (w : ZMod M) * sg (ZMod M) γ =
        GL2.upper (x : ZMod M) * GL2.lower (y : ZMod M) * GL2.upper (z : ZMod M) := by
  obtain ⟨w, x, y, z, hw, _, eq⟩ :=
    GL2.stable_iff_factor.mp GL2.stable_of_finite (sg (ZMod M) γ) (det_sg _ _)
  obtain ⟨w, rfl⟩ := ZMod.intCast_surjective w
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  let reduce := ZMod.castHom h (ZMod N)
  have hw₁ : (w : ZMod N) = 1 := by
    obtain ⟨t, ht⟩ := hw
    have hc : reduce (sg (ZMod M) γ).c = 0 := by
      rw [← GL2.map_c, map_sg, hγ, GL2.one_c]
    apply sub_eq_zero.mp
    simpa only [map_sub, map_intCast, map_one, map_mul, hc, zero_mul] using congrArg reduce ht
  have reduced := congrArg (GL2.map reduce) eq
  simp only [map_mul, GL2.map_lower, GL2.map_upper, map_intCast, map_sg, hγ, mul_one, hw₁] at reduced
  have hy : (y : ZMod N) = 1 := by
    simpa using congrArg GL2.c reduced.symm
  refine ⟨w, x, y, z, hw₁, ?_, hy, ?_, eq⟩
  · simpa [hy] using congrArg GL2.a reduced.symm
  · simpa [hy] using congrArg GL2.d reduced.symm

lemma relative_factor {N M : ℕ} [NeZero M] (h : N ∣ M)
    (γ : SG) (hγ : sg (ZMod N) γ = 1) :
    ∃ w x y z : ℤ, (w : ZMod N) = y ∧ (x : ZMod N) = 0 ∧ (z : ZMod N) = 0 ∧
      GL2.lower (w : ZMod M) * sg (ZMod M) γ =
        GL2.upper (x : ZMod M) * GL2.lower (y : ZMod M) * GL2.upper (z : ZMod M) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, eq⟩ := relative_factor_one h γ hγ
  exact ⟨w, x, y, z, hw.trans hy.symm, hx, hz, eq⟩

/-- A natural exponent suffices even for a negative multiple of N. -/
private lemma nat_multiple_mod {N M : ℕ} [NeZero M] (t : ℤ) (ht : (t : ZMod N) = 0) :
    ∃ n : ℕ, (t : ZMod M) = n * (N : ZMod M) := by
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mp ht
  refine ⟨(k : ZMod M).val, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]

/-- In the quotient modulo M the ordered word is L, C, L, U, where
C is the conjugate of U by the inverse of the fixed matrix L(1). -/
theorem sg_ordered_factor {N M : ℕ} [NeZero M] (h : N ∣ M)
    (γ : SG) (hγ : sg (ZMod N) γ = 1) :
    ∃ a b c d : ℕ, sg (ZMod M) γ = sg (ZMod M)
      (SG.lower N ^ a * ((SG.lower 1)⁻¹ * SG.upper N * SG.lower 1) ^ b *
        SG.lower N ^ c * SG.upper N ^ d) := by
  obtain ⟨w, x, y, z, hw, hx, hy, hz, eq⟩ := relative_factor_one h γ hγ
  obtain ⟨a, ha⟩ := nat_multiple_mod (N := N) (M := M) (1 - w) (by simp [hw])
  obtain ⟨b, hb⟩ := nat_multiple_mod (M := M) x hx
  obtain ⟨c, hc⟩ := nat_multiple_mod (N := N) (M := M) (y - 1) (by simp [hy])
  obtain ⟨d, hd⟩ := nat_multiple_mod (M := M) z hz
  have conjugate : ((SG.lower 1)⁻¹ * SG.upper N * SG.lower 1) ^ b =
      (SG.lower 1)⁻¹ * SG.upper N ^ b * SG.lower 1 := by
    simpa only [inv_inv] using (conj_pow (a := (SG.lower 1)⁻¹) (b := SG.upper N) (i := b))
  refine ⟨a, b, c, d, ?_⟩
  rw [conjugate]
  simp only [map_mul, map_pow, map_inv, SG.sg_lower, SG.sg_upper, Int.cast_natCast,
    Int.cast_one, GL2.lower_pow, GL2.upper_pow, ← ha, ← hb, ← hc, ← hd, Int.cast_sub]
  -- L(1-w) L(1)⁻¹ = L(-w) and L(1) L(y-1) = L(y).
  rw [← inv_mul_eq_iff_eq_mul.mpr eq.symm]
  simp [sub_eq_neg_add, GL2.lower_add, GL2.lower_neg, mul_assoc]

/-- A submonoid containing the deeper kernel contains the full level N
kernel exactly when it contains the three fixed unipotents. -/
theorem sg_three_iff {N M : ℕ} [NeZero M] (h : N ∣ M) (H : Submonoid SG)
    (deep : (sg (ZMod M)).ker.toSubmonoid ≤ H) :
    (sg (ZMod N)).ker.toSubmonoid ≤ H ↔
      SG.lower N ∈ H ∧ (SG.lower 1)⁻¹ * SG.upper N * SG.lower 1 ∈ H ∧ SG.upper N ∈ H := by
  constructor
  · intro all
    have member (δ : SG) (hδ : sg (ZMod N) δ = 1) : δ ∈ H := all hδ
    exact ⟨member _ (by simp), member _ (by simp), member _ (by simp)⟩
  · rintro ⟨lower, conj, upper⟩ γ hγ
    obtain ⟨a, b, c, d, eq⟩ := sg_ordered_factor h γ hγ
    let δ := SG.lower N ^ a * ((SG.lower 1)⁻¹ * SG.upper N * SG.lower 1) ^ b *
      SG.lower N ^ c * SG.upper N ^ d
    have word : δ ∈ H := by
      have firstTwo := H.mul_mem (H.pow_mem lower a) (H.pow_mem conj b)
      have firstThree := H.mul_mem firstTwo (H.pow_mem lower c)
      exact H.mul_mem firstThree (H.pow_mem upper d)
    have remainder : δ⁻¹ * γ ∈ H := by
      apply deep
      change sg (ZMod M) (δ⁻¹ * γ) = 1
      change sg (ZMod M) γ = sg (ZMod M) δ at eq
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    simpa using H.mul_mem word remainder

/-- A multiplicatively closed property that holds near the identity
extends to the whole level if it holds on the three fixed generators. -/
lemma gamma_induction_three {N : ℕ} (hN : N ≠ 0) {R : QG → Prop}
    (germ : ∀ᶠ x in congrFilter, R x)
    (mul : ∀ x ∈ GammaQ N, R x → ∀ y ∈ GammaQ N, R y → R (x * y))
    (lower : R (sgQ (SG.lower N)))
    (conj : R (sgQ ((SG.lower 1)⁻¹ * SG.upper N * SG.lower 1)))
    (upper : R (sgQ (SG.upper N))) :
    ∀ x ∈ GammaQ N, R x := by
  have : NeZero N := ⟨hN⟩
  obtain ⟨L, hL, near⟩ := congrFilter_iff.mp germ
  let H : Submonoid SG := {
    carrier := {γ | sgQ γ ∈ GammaQ N ∧ R (sgQ γ)}
    one_mem' := by
      change sgQ 1 ∈ GammaQ N ∧ R (sgQ 1)
      rw [map_one]
      exact ⟨(GammaQ N).one_mem, near 1 (GammaQ L).one_mem⟩
    mul_mem' := by
      intro x y hx hy
      change sgQ (x * y) ∈ GammaQ N ∧ R (sgQ (x * y))
      rw [map_mul]
      exact ⟨(GammaQ N).mul_mem hx.1 hy.1, mul _ hx.1 hx.2 _ hy.1 hy.2⟩
  }
  -- Level L*N lies in both the domain of the property and its given germ.
  have hM : L * N ≠ 0 := mul_ne_zero hL hN
  have : NeZero (L * N) := ⟨hM⟩
  have deep : (sg (ZMod (L * N))).ker.toSubmonoid ≤ H := by
    intro γ hγ
    have hm := (sgQ_mem_GammaQ (L * N) γ).mpr hγ
    exact ⟨GammaQ_anti hM (dvd_mul_left ..) hm, near _ (GammaQ_anti hM (dvd_mul_right ..) hm)⟩
  have all : (sg (ZMod N)).ker.toSubmonoid ≤ H := by
    apply (sg_three_iff (dvd_mul_left N L) H deep).mpr
    exact ⟨⟨(sgQ_mem_GammaQ ..).mpr (by simp), lower⟩,
      ⟨(sgQ_mem_GammaQ ..).mpr (by simp), conj⟩,
      ⟨(sgQ_mem_GammaQ ..).mpr (by simp), upper⟩⟩
  intro x hx
  obtain ⟨γ, rfl⟩ := GammaQ.exists_sgQ hx
  have member : γ ∈ H := all ((sgQ_mem_GammaQ N γ).mp hx)
  exact member.2

open scoped OnePoint

lemma gamma_induction {N : ℕ} (hN : N ≠ 0) {R : QG → Prop}
    (germ : ∀ᶠ x in congrFilter, R x)
    (mul : ∀ x ∈ GammaQ N, R x → ∀ y ∈ GammaQ N, R y → R (x * y))
    (fix : ∀ x ∈ GammaQ N, ∀ a : P, x • a = a → R x) :
    ∀ x ∈ GammaQ N, R x := by
  have : NeZero N := ⟨hN⟩
  apply gamma_induction_three hN germ mul
  · refine fix _ ?_ ↑(0 : ℚ) ?_
    · rw [sgQ_mem_GammaQ]
      simp
    simp [QG.smul_zero]
  · refine fix _ ?_ ((sgQ (SG.lower 1))⁻¹ • ∞) ?_
    · rw [sgQ_mem_GammaQ]
      simp
    have hi : sgQ (SG.upper N) • (∞ : P) = ∞ := by simp
    rw [map_mul, map_mul, map_inv, mul_smul, smul_inv_smul, mul_smul, hi]
  · refine fix _ ?_ ∞ ?_
    · rw [sgQ_mem_GammaQ]
      simp
    simp

theorem par_ext
    {N : ℕ} (hN : N ≠ 0)
    {W : Type*} [AddCommGroup W]
    {f g : QG → W} (hf : Par N f) (hg : Par N g) (e : GermEq f g)
    : ∀ x ∈ GammaQ N, f x = g x := by
  apply gamma_induction hN e
  · intro x hx ex y hy ey
    rw [hf.mul x hx y hy, hg.mul x hx y hy, ex, ey]
  · intro x hx a h
    rw [hf.vanishes x hx a h, hg.vanishes x hx a h]

end OAI.NumberTheory.RankCircuits.XL.Auto
