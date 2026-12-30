/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Complex.ExponentialBounds

public import OAI.NumberTheory.RankCircuits.XL.GK.Glow
public import OAI.NumberTheory.RankCircuits.XL.GK.Num
import OAI.NumberTheory.RankCircuits.EC.Extend
import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open scoped LaurentSeries PowerSeries
open PowerSeries hiding X
open LaurentSeries (HasSumAt Represents)

open IntermediateField

/-- Two embeddings of a number field into ℂ differ by an automorphism. -/
private lemma extend_embedding (K : Type) [Field K] [NumberField K] (f g : K →+* ℂ) :
    ∃ σ : Gal(ℂ/ℚ), ∀ x, σ (f x) = g x := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨e, he⟩ := EC.extend_pair f g
  exact ⟨e.toRatAlgEquiv, he⟩

lemma high_auto {x : ℂ} (hx : x ≠ 0) (hi : IsIntegral ℤ x) :
    ∃ σ : Gal(ℂ/ℚ), 1 ≤ ‖σ x‖ := by
  let K := ℚ⟮x⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional (hi.tower_top (A:=ℚ))
  have : NumberField K := NumberField.of_module_finite ℚ K
  let a : K := ⟨x,mem_adjoin_simple_self _ _⟩
  have ha : a ≠ 0 := fun e => hx (congrArg Subtype.val e)
  have ha_int : IsIntegral ℤ a :=
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp hi
  obtain ⟨φ, hφ⟩ := NumberField.exists_conjugate_one_le_norm
    (K := K) (α := ⟨a, ha_int⟩) (fun h => ha (congrArg Subtype.val h))
  obtain ⟨σ, hσ⟩ := extend_embedding K K.val.toRingHom φ
  exact ⟨σ, (hσ a).symm ▸ (show 1 ≤ ‖φ a‖ from hφ)⟩

abbrev tint (σ : Gal(ℂ/ℚ)) := PowerSeries.map σ.toRingEquiv.toRingHom

open Filter

lemma uniform_tint {L : Subfield ℂ} [NumberField L] {g : ℂ⟦X⟧}
    (hg : ∀ i, coeff i g ∈ L) {ι : Type*} {F : Filter ι} {P : ι → ℂ⟦X⟧ → Prop}
    (h : ∀ σ, ∀ᶠ i in F, P i (tint σ g)) :
    ∀ᶠ i in F, ∀ σ, P i (tint σ g) := by
  -- Each conjugate series depends only on the restriction of σ to L.
  let conjugate (φ : L →ₐ[ℚ] ℂ) := mk fun n => φ ⟨_, hg n⟩
  have finite : (Set.range fun σ => tint σ g).Finite := by
    apply (Set.finite_range conjugate).subset
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ.toAlgHom.comp L.subtype.toRatAlgHom, ?_⟩
    ext n
    rw [coeff_mk, coeff_map]
    rfl
  suffices ∀ᶠ i in F, ∀ f ∈ Set.range (fun σ => tint σ g), P i f by
    simpa only [Set.forall_mem_range] using this
  exact finite.eventually_all.mpr (by simpa only [Set.forall_mem_range] using h)

variable {N : ℕ} [NeZero N]

def Dimmer (N : ℕ) (u : ℂ) : Prop :=
  u ≠ 0 ∧ ∀ σ : Gal(ℂ/ℚ), ‖σ u‖ ≤ Real.exp (1 / (2 * (N : ℝ) ^ 4))

lemma dimmer_of (hn : (10:ℝ) ≤ N) {p : Primes} (hp : p.val ≤ N)
    {u : ℂ} (hu : u ^ (N^10) = p.val ^ 2) : Dimmer N u := by
  constructor
  · rintro rfl
    rw [zero_pow (NeZero.ne _)] at hu
    exact pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero) hu.symm
  intro σ
  apply le_of_pow_le_pow_left₀ (NeZero.ne (N^10)) (Real.exp_pos _).le
  rw [← norm_pow,← map_pow,hu,map_pow,map_natCast,norm_pow,Complex.norm_natCast,
    ← Real.exp_nat_mul,Nat.cast_pow,show (N:ℝ)^10*(1/(2*N^4)) = N^6/2 by field_simp]
  calc
    _ ≤ (N:ℝ)^2 := by gcongr
    _ ≤ N^6/2 + 1 := by
      have : (2:ℝ) ≤ (N:ℝ)^4 := by
        exact le_trans (by norm_num : (2:ℝ) ≤ 10^4) (by gcongr)
      nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr this)]
    _ ≤ _ := Real.add_one_le_exp _

/-- A short truncation to a small alphabet cannot vanish. -/
lemma same_black (hn : (10:ℝ) ≤ N)
    {A : ℕ} (ha : 0 < A) {u : ℂ} (hu : Dimmer N u) {g : ℂ⟦X⟧}
    (hg : ∀ σ, Glow N (tint σ g) A)
    (hi : ∀ i, IsIntegral ℤ (coeff i (rescale u g)))
    (hz : ∀ i < A*N^5, IsIntegral ℤ (coeff i (rescale u g) / ↑((2:ℕ)^(2*A)))) :
    g = 0 := by
  by_contra hne
  let m := g.order.toNat
  have hm : coeff m g ≠ 0 := coeff_order hne
  let x := coeff m (rescale u g)
  have hx : x ≠ 0 := by
    rw [show x = _ from coeff_rescale ..]
    exact mul_ne_zero (pow_ne_zero _ hu.1) hm
  have H (σ : Gal(ℂ/ℚ)) : ‖σ x‖ ≤ Real.exp (A-m/(2*(N:ℝ)^4)) := by
    have h := (hg σ).gain hn (m:=m) (by simpa [tint] using hm) (by
      intro i hi
      rw [coeff_map,coeff_of_lt_order_toNat i hi,map_zero])
    rw [coeff_map] at h
    unfold x; rw [coeff_rescale,map_mul,map_pow,norm_mul,norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu.2 σ) _) h
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact le_of_eq (by ring_nf)
  have hlt : m < A*N^5 := by
    obtain ⟨σ,hσ⟩ := high_auto hx (hi m)
    have bd := hσ.trans (H σ)
    rw [Real.one_le_exp_iff,sub_nonneg,div_le_iff₀ (by positivity)] at bd
    have : (m:ℝ) < A*(N:ℝ)^5 := by
      refine bd.trans_lt ?_
      rw [pow_succ' (N:ℝ) 4]
      gcongr
      linarith
    exact_mod_cast this
  obtain ⟨σ,hσ⟩ := high_auto (hi:=hz m hlt) (div_ne_zero hx (Nat.cast_ne_zero.mpr (by positivity)))
  rw [map_div₀,map_natCast,norm_div,Complex.norm_natCast,Nat.cast_pow,Nat.cast_ofNat,
    le_div_iff₀ (by positivity),one_mul,pow_mul] at hσ
  refine not_lt_of_ge (hσ.trans (H σ)) ?_
  calc
    _ ≤ Real.exp A := Real.exp_le_exp.mpr (sub_le_self _ (by positivity))
    _ < _ := by
      rw [← mul_one (A:ℝ),Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_three]) (Real.exp_pos _).le ha.ne'

/-- If differences are low-cost, distinct rows are distinguishable. -/
lemma bright_rows (hn : (10:ℝ) ≤ N)
    {A : ℕ} (ha : 0 < A) {u : ℂ} (hu : Dimmer N u)
    {ι : Type*} [Finite ι] (row : ι → ℂ⟦X⟧) (hr : Function.Injective row)
    (L : Subfield ℂ) [NumberField L]
    (hl : ∀ i m, coeff m (rescale u (row i)) ∈ L)
    (hi : ∀ i m, IsIntegral ℤ (coeff m (rescale u (row i))))
    (hg : ∀ i j σ, Glow N (tint σ (row i - row j)) A) :
    Nat.card ι ≤ 2 ^ (2*A * Module.finrank ℚ L * (A*N^5)) := by
  let C := 2 ^ (2*A)
  have hc : C ≠ 0 := NeZero.ne _
  choose code hcode using fun i (m : Fin (A*N^5)) =>
    spells_exists (m:=C) (hl i m) (hi i m)
  have : Finite (Alphabet L C) := Nat.finite_of_card_ne_zero (by
    rw [card_Alphabet]
    exact pow_ne_zero _ hc)
  rw [pow_mul,pow_mul _ (2*A),← card_Alphabet,← Nat.card_fin (A*N^5),← Nat.card_fun]
  refine Nat.card_le_card_of_injective code ?_
  intro i j e
  apply hr
  exact sub_eq_zero.mp (same_black hn ha hu (hg i j)
    (fun m => by rw [map_sub,map_sub]; exact (hi i m).sub (hi j m))
    (fun m hm => by
      rw [map_sub,map_sub]
      exact spells_div (hcode i ⟨m,hm⟩) (by rw [e]; exact hcode _ _) hc))

end OAI.NumberTheory.RankCircuits.XL.GK
