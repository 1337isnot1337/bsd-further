/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spindle.Surface
import Mathlib.RingTheory.Filtration

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

open Surface IsLocalRing

variable {p : Nat.Primes} {f : ℕ+}
local notation "R" => Surface p f

structure Strand (ζ : R →+* Cp p) (ξ : R) : Prop where
  zero : ζ ξ = 0
  bound (x) : ‖ζ x‖ ≤ 1
  lt : ‖ζ u‖ < 1
  pos : 0 < ‖ζ u‖
  mass : ∃ i, ‖Base.age i (con ξ)‖ = ‖(p.val : Cp p)‖

namespace Strand

variable {ζ : Surface p f →+* Cp p} {ξ : Surface p f} (H : Strand ζ ξ)
include H

omit H in
lemma p_lt : ‖(p.val : Cp p)‖ < 1 := by
  rw [cp_norm_p]; exact inv_lt_one_of_one_lt₀ (W.q_gt p)

lemma pivot : Associated (con ξ) (p.val : Base p f) := by
  obtain ⟨i, hi⟩ := H.mass
  obtain ⟨a, e⟩ := (Base.p_dvd (con ξ)).mpr
    (mt (Base.unit _ i).mp (hi.trans_lt p_lt).ne)
  rw [e, map_mul, map_natCast, norm_mul] at hi
  rw [e]
  apply associated_mul_unit_left
  rw [Base.unit a i]
  exact (mul_eq_left₀ (norm_ne_zero_iff.mpr (W.p_unit p).ne_zero)).mp hi

lemma regular : IsRegular ξ := by
  rw [isRegular_iff_ne_zero]
  intro h
  exact (H.pivot.ne_zero_iff.mpr Base.p_prime.ne_zero) (by rw [h, map_zero])

lemma peel (x : R) (hx : ¬ IsUnit x) : ∃ a b, x = u * a + ξ * b := by
  have hm : x ∈ maximalIdeal R := hx
  rw [maximal_of_con H.pivot, Ideal.mem_span_pair] at hm
  obtain ⟨a, b, h⟩ := hm
  exact ⟨b, a, by rw [← h, mul_comm a, mul_comm b, add_comm]⟩

/-- Modulo `ξ`, every nonzero class is a power of `u` times a unit. -/
lemma form (x : R) (hx : ¬ ξ ∣ x) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ξ ∣ x - u ^ n * a := by
  let π := Ideal.Quotient.mk (Ideal.span {ξ})
  -- Krull intersection on the finite R-module R/(ξ) bounds the exponent.
  have hfin : FiniteMultiplicity (π u) (π x) := by
    by_contra h
    apply hx
    have hu : Ideal.span {(u : R)} ≠ ⊤ :=
      mt Ideal.span_singleton_eq_top.mp u_prime.not_isUnit
    rw [← Ideal.Quotient.eq_zero_iff_dvd, ← Submodule.mem_bot R,
      ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ hu, Submodule.mem_iInf]
    intro n
    obtain ⟨a, ha⟩ := FiniteMultiplicity.not_iff_forall.mp h n
    rw [ha, ← map_pow]
    have hu_mem := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (u : R)) n
    exact Submodule.smul_mem_smul hu_mem (Submodule.mem_top (x := a))
  obtain ⟨b, e, hb⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨multiplicity (π u) (π x), a, ?_, ?_⟩
  · by_contra hn
    obtain ⟨c, d, rfl⟩ := H.peel a hn
    apply hb
    exact ⟨π c, by simp [π]⟩
  · rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_mul, map_pow]
    exact e

lemma kills {x} (h : ξ ∣ x) : ζ x = 0 := by
  obtain ⟨_,rfl⟩ := h
  rw [map_mul,H.zero,zero_mul]

lemma dvd (x : R) : ξ ∣ x ↔ ζ x = 0 := by
  refine ⟨H.kills,fun h => ?_⟩
  by_contra hn
  obtain ⟨n,a,ha,e⟩ := H.form x hn
  have e' := H.kills e
  rw [map_sub,sub_eq_zero,h,map_mul,map_pow] at e'
  exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp H.pos)) (ha.map _).ne_zero e'.symm

lemma norm_le_u {x : R} (hx : ¬ IsUnit x) : ‖ζ x‖ ≤ ‖ζ u‖ := by
  obtain ⟨a, b, rfl⟩ := H.peel x hx
  rw [map_add, map_mul, map_mul, H.zero, zero_mul, add_zero, norm_mul]
  exact mul_le_of_le_one_right H.pos.le (H.bound a)

lemma unit_norm (x : R) : IsUnit x ↔ ‖ζ x‖ = 1 := by
  constructor
  · intro h
    obtain ⟨y,e⟩ := h.exists_right_inv
    refine (H.bound x).antisymm ?_
    rw [← norm_one (α := Cp p),← map_one ζ, ← e,map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H.bound _)
  · intro h
    by_contra hn
    exact ((H.norm_le_u hn).trans_lt H.lt).ne h

lemma normalized (x : R) (hx : ζ x ≠ 0) :
    ∃ (n : ℕ) (a : R), IsUnit a ∧ ζ x = ζ u ^ n * ζ a := by
  obtain ⟨n,a,ha,e⟩ := H.form x (mt H.kills hx)
  rw [H.dvd,map_sub,map_mul,map_pow,sub_eq_zero] at e
  exact ⟨n,a,ha,e⟩

lemma equation (e : ℕ) (he : e ≠ 0) (hv : ‖ζ u‖^e = ‖(p.val:Cp p)‖) :
    ∃ a b : R, IsUnit a ∧ IsUnit b ∧ ξ = (p.val:R) * a - u^e * b := by
  have hp : ζ (p.val : R) ≠ 0 := by simpa using (W.p_unit p).ne_zero
  obtain ⟨n, c, hc, hd⟩ := H.form (p.val : R) (mt H.kills hp)
  have h := H.kills hd
  rw [map_sub, sub_eq_zero, map_mul, map_pow] at h
  have en := congrArg norm h
  rw [norm_mul, norm_pow, (H.unit_norm _).mp hc, mul_one, map_natCast, ← hv] at en
  obtain rfl := (pow_right_strictAnti₀ H.pos H.lt).injective en.symm

  -- Taking constant terms gives p = con ξ * con d. Since con ξ is
  -- associated to p, irreducibility forces con d to be a unit.
  obtain ⟨d, hd⟩ := hd
  have g := congrArg con hd
  rw [map_sub, map_natCast, map_mul, map_pow, con_u, zero_pow he, zero_mul,
    sub_zero, map_mul] at g
  have du : IsUnit d := by
    rw [unit]
    exact (Base.p_prime.irreducible.isUnit_or_isUnit g).resolve_left
      (mt H.pivot.isUnit Base.p_not_unit)
  obtain ⟨a, ea⟩ := du.exists_right_inv
  have ha := IsUnit.of_mul_eq_one_right d ea
  exact ⟨a, c * a, ha, hc.mul ha, by rw [← mul_assoc, ← sub_mul, hd, mul_assoc, ea, mul_one]⟩

/-- A norm inequality gives an integral multiplier, even when both values vanish. -/
lemma mul_of_norm_le (x y : R) (h : ‖ζ x‖ ≤ ‖ζ y‖) : ∃ c, ζ x = ζ c * ζ y := by
  by_cases hx : ζ x = 0
  · exact ⟨0, by simp [hx]⟩
  have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  obtain ⟨m, a, ha, ea⟩ := H.normalized x hx
  obtain ⟨n, b, hb, eb⟩ := H.normalized y hy
  rw [ea, eb, norm_mul, norm_mul, norm_pow, norm_pow,
    (H.unit_norm _).mp ha, (H.unit_norm _).mp hb, mul_one, mul_one] at h
  have hnm : n ≤ m := (pow_right_strictAnti₀ H.pos H.lt).le_iff_ge.mp h
  obtain ⟨c, hc⟩ := mul_dvd_mul (pow_dvd_pow (u : R) hnm) (hb.dvd : b ∣ a)
  refine ⟨c, ?_⟩
  rw [ea, eb, mul_comm (ζ c), ← map_pow, ← map_mul, hc, map_mul, map_mul, map_pow]

lemma quotient (x y : R) (h : ‖ζ x‖ ≤ ‖ζ y‖) : ζ x / ζ y ∈ ζ.range := by
  by_cases hy : ζ y = 0
  · simp [hy]
  obtain ⟨c, hc⟩ := H.mul_of_norm_le x y h
  exact ⟨c, (eq_div_iff hy).mpr hc.symm⟩

open IntermediateField

lemma lifts {K : Type} [Field K] [NumberField K] (v : FinEmb K p)
    (t : K) (ht : ℚ⟮t⟯ = ⊤) (h : v t ∈ ζ.range)
    (x : K) (hx : ‖v x‖ ≤ 1) : v x ∈ ζ.range := by
  let L := Subfield.closure (ζ.range : Set (Cp p))
  let I : IntermediateField ℚ K :=
    (L.comap v).toIntermediateField (by intro q; simp)
  have h' : v x ∈ L := by
    change x ∈ I
    exact (ht ▸ adjoin_simple_le_iff.mpr (show t ∈ I from Subfield.subset_closure h) :
      (⊤ : IntermediateField ℚ K) ≤ I) (mem_top)
  rw [show L = Subfield.closure ↑ζ.range from rfl,
    Subfield.mem_closure_iff,Subring.closure_eq] at h'
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,e⟩ := h'
  rw [← e] at hx ⊢
  by_cases hb : ζ b = 0
  · simp [hb]
  rw [norm_div,div_le_one (norm_pos_iff.mpr hb)] at hx
  exact H.quotient _ _ hx

end Strand

end OAI.NumberTheory.RankCircuits.Spindle
