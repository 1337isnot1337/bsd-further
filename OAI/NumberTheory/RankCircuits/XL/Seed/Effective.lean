/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.DNorm
public import OAI.NumberTheory.RankCircuits.XL.Seed.Near
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Finite shelves of effective divisors. -/

variable {K : Type*} [Field K] [NumberField K]

abbrev deg (K : Type*) [Field K] [NumberField K] := Module.finrank ℚ K
namespace D

variable {I J : D K} {p : Nat.Primes}

lemma size_dvd (hi : 0 ≤ I) (h : I ≤ J) : I.size ∣ J.size :=
  ⟨_,by simpa using size_add hi (sub_nonneg.mpr h)⟩

/-- An effective divisor is bounded by the principal divisor of its size. -/
lemma le_divisor_size (h : 0 ≤ I) : I ≤ divisor (I.size : K) := by
  -- The index annihilates the class of 1 in the quotient lattice.
  have one : (1 : K) ∈ (0 : D K).lat := lat_zero.mpr ⟨1, rfl⟩
  have ne : (I.size : K) ≠ 0 := Nat.cast_ne_zero.mpr (size_pos h).ne'
  apply (lat_iff ne).mp
  simpa only [size, nsmul_eq_mul, mul_one] using I.lat.nsmul_relIndex_mem one

lemma size_one (h : 0 ≤ I) (e : I.size = 1) : I = 0 := by
  apply le_antisymm _ h
  simpa only [e, Nat.cast_one, divisor_one] using le_divisor_size h

lemma no_dvd (h : 0 ≤ I) (a : Away (above K p) I) : ¬ p.val ∣ I.size := by
  suffices M : 0 ≤ I ∧ ¬ p.val ∣ I.size by exact M.2
  refine pos_ind (motive := fun J ↦ 0 ≤ J ∧ ¬ p.val ∣ J.size) h
    ⟨le_rfl,by rw [size_zero]; exact p.prop.not_dvd_one⟩ ?_ ?_
  · rintro _ _ ⟨h,i⟩ ⟨g,j⟩
    exact ⟨add_nonneg h g,by rw [size_add h g,p.prop.dvd_mul]; exact not_or.mpr ⟨i,j⟩⟩
  · intro v hv
    refine ⟨v.atom_nn, fun d ↦ a.notMem hv (mem_above.mpr (Subtype.ext ?_))⟩
    rw [size_atom,v.q_eq] at d
    exact ((Nat.prime_dvd_prime_iff_eq p.prop v.p.prop).mp (p.prop.dvd_of_dvd_pow d)).symm

lemma shelf_finite (n : ℕ) : {I : D K | 0 ≤ I ∧ I.size = n}.Finite := by
  apply (Set.finite_Icc 0 (divisor (n : K))).subset
  rintro I ⟨h, rfl⟩
  exact ⟨h, le_divisor_size h⟩

def shelf (K : Type*) [Field K] [NumberField K] (n : ℕ) : Finset (D K) := (shelf_finite n).toFinset

@[simp] lemma mem_shelf {n : ℕ} : I ∈ shelf K n ↔ 0 ≤ I ∧ I.size = n := by simp [shelf]

@[simp] lemma shelf_zero : shelf K 0 = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
    (size_pos (mem_shelf.mp h).1).ne' (mem_shelf.mp h).2

@[simp] lemma shelf_one : shelf K 1 = {0} := by
  ext; rw [mem_shelf,Finset.mem_singleton]
  exact ⟨fun h ↦ size_one h.1 h.2, by rintro rfl; simp⟩

end D

lemma degree_bound (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    ∑ v ∈ above K p, v.f ≤ deg K := by
  let P := Ideal.span {(p.val : ℤ)}
  have : P.IsMaximal := (Nat.prime_iff_prime_int.mp p.prop).isMaximal_span_singleton
  let place : above K p → P.primesOver (𝓞 K) := fun v ↦
    ⟨v.val.asIdeal, v.val.isPrime, ⟨by
      simpa only [P, mem_above.mp v.prop] using v.val.under_eq.symm⟩⟩
  -- Each place contributes at least its residue degree to the fundamental identity.
  rw [deg, ← RingOfIntegers.rank, ← Ideal.sum_ramification_inertia_eq_finrank P,
    ← Finset.sum_attach]
  refine Finset.sum_le_sum_of_injOn place ?_ (Finset.subset_univ _) ?_ ?_
  · intro v _ w _ eq
    exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val eq))
  · exact fun v _ ↦ Nat.le_mul_of_pos_left _ v.val.e_pos
  · exact fun _ _ _ ↦ Nat.zero_le _
