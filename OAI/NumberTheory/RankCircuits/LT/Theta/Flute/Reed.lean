/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.RankCircuits.LT.Base.Ground
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Rat.BigOperators

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open XL Seed North
open Filter Topology IsUltrametricDist

namespace Flute

def ej : AddChar ℝ ℂ where
  toFun x := Complex.exp (x * (2 * Real.pi * Complex.I))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma ej_rat (x : ℚ) : ej x = 1 ↔ ∃ n : ℤ, x = n := by
  simp [ej, Complex.exp_eq_one_iff, Real.pi_ne_zero]
  exact_mod_cast Iff.rfl

variable {p : Nat.Primes}

private lemma plus {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x+y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

private lemma minus {x y : ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x-y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact plus hx (by simpa)

lemma ej_rat' (x : ℚ) : ej x = 1 ↔ ∀ p : Nat.Primes, ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [ej_rat]
  constructor
  · rintro ⟨n, rfl⟩ p
    simpa using norm_intCast_le_one ℚ_[p] n
  intro h
  use x.num
  symm
  apply (x.den_eq_one_iff).mp
  by_contra hne
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hne
  let : Fact q.Prime := ⟨hq⟩
  have hu : IsUnit (x.den : ℤ_[q]) := PadicInt.isUnit_den x (h ⟨q,hq⟩)
  exact (PadicInt.isUnit_iff.mp hu).ge.not_gt (PadicInt.norm_natCast_lt_one_iff.mpr hd)

def Slice (x : ℚ_[p]) (r : ℚ) : Prop := ‖x - r‖ ≤ 1 ∧ ∀ q : Nat.Primes, q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1

lemma exists_slice (x : ℚ_[p]) : ∃ r, Slice x r := by
  let t := (p.val : ℚ_[p])
  have t0 : t ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have h : Tendsto (fun n : ℕ => ‖x * t^n‖) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖t‖ < 1 from Padic.norm_p_lt_one)
    simpa using (ht.const_mul x).norm
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds zero_lt_one)).exists
  let y : ℤ_[p] := ⟨x * t^n, hn.le⟩
  obtain ⟨m,hm⟩ := PadicInt.denseRange_natCast.exists_dist_lt y
    (show 0 < ‖t^n‖ from norm_pos_iff.mpr (pow_ne_zero _ t0))
  refine ⟨(m : ℚ) / p.val^n, ?_, ?_⟩
  · push_cast
    rw [sub_div' (pow_ne_zero n t0), norm_div]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    rw [dist_eq_norm, PadicInt.norm_def] at hm
    simpa using hm.le
  · intro q hq
    push_cast
    rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes q.prop p.prop).mpr (fun h => hq (Subtype.ext h))),
      one_pow, div_one]
    apply norm_natCast_le_one

def low (x : ℚ_[p]) : ℂ := (ej (exists_slice x).choose)⁻¹

lemma Slice.value {x : ℚ_[p]} {r : ℚ} (h : Slice x r) :
    low x = (ej r)⁻¹ := by
  let s := (exists_slice x).choose
  have hs : Slice x s := (exists_slice x).choose_spec
  change (ej s)⁻¹ = _
  rw [inv_inj, ← div_eq_one_iff_eq (ej.val_isUnit _).ne_zero,
    ← ej.map_sub_eq_div, ← Rat.cast_sub, ej_rat']
  intro q
  rw [Rat.cast_sub]
  by_cases e : q = p
  · subst q
    simpa using minus h.1 hs.1
  exact minus (hs.2 q e) (h.2 q e)

lemma low_eq_one {x : ℚ_[p]} : low x = 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · obtain ⟨r,h⟩ := exists_slice x
    rw [h.value, inv_eq_one, ej_rat']
    intro hr
    simpa using plus h.1 (hr p)
  · intro hx
    have : Slice x 0 := by simpa [Slice]
    simp [this.value]

lemma low_add (x y : ℚ_[p]) : low (x+y) = low x * low y := by
  obtain ⟨r,h⟩ := exists_slice x
  obtain ⟨s,j⟩ := exists_slice y
  have : Slice (x+y) (r+s) := by
    refine ⟨?_, fun q e => ?_⟩
    · rw [Rat.cast_add, add_sub_add_comm]
      exact plus h.1 j.1
    · rw [Rat.cast_add]
      exact plus (h.2 q e) (j.2 q e)
  rw [this.value,h.value,j.value,Rat.cast_add,ej.map_add_eq_mul,mul_inv]

lemma map_sum_eq_prod {A ι : Type} [AddCommMonoid A] (χ : AddChar A ℂ)
    (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) :=
  map_prod χ.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

end Flute

namespace Ground
open Flute

def ψ (r : Row) : AddChar (Ground r) ℂ :=
  match r with
  | none => ej
  | some _ => {
    toFun := low
    map_zero_eq_one' := low_eq_one.mpr (by simp)
    map_add_eq_mul' := low_add
  }

lemma ψ_none (x : ℝ) :
    ψ none x = Complex.exp (x * (2 * Real.pi * Complex.I)) := rfl

lemma ψ_some_one {p : Nat.Primes} {x : ℚ_[p]} :
    ψ (some p) x = 1 ↔ ‖x‖ ≤ 1 :=
  low_eq_one

@[fun_prop] lemma continuous_ψ (r : Row) : Continuous (ψ r) := by
  cases r with
  | none =>
    change Continuous (fun x : ℝ => Complex.exp (x * (2 * Real.pi * Complex.I)))
    fun_prop
  | some p =>
    change Continuous (fun x : ℚ_[p] => low x)
    apply continuous_iff_continuousAt.mpr
    intro x
    refine continuousAt_const (y:=low x) |>.congr ?_
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    have : low (y-x) = 1 := low_eq_one.mpr (by rw [← dist_eq_norm]; exact hy.le)
    simpa [this] using (low_add (y-x) x).symm

lemma norm_ψ (r : Row) (x : Ground r) : ‖ψ r x‖ = 1 := by
  have h (y : ℝ) : ‖ej y‖ = 1 := by simp [ej,Complex.norm_exp]
  cases r with
  | none => exact h x
  | some p =>
    change ‖low x‖ = 1
    rw [low,norm_inv,h,inv_one]

lemma ψ_nontrivial (r : Row) : ∃ x, ψ r x ≠ 1 := by
  cases r with
  | none =>
    refine ⟨((1:ℝ)/2), ?_⟩
    rw [ψ_none]
    convert show Complex.exp (Real.pi * Complex.I) ≠ 1 by rw [Complex.exp_pi_mul_I]; norm_num using 2
    push_cast
    ring
  | some p =>
    obtain ⟨x,h⟩ := NormedField.exists_lt_norm ℚ_[p] 1
    exact ⟨x, mt ψ_some_one.mp h.not_ge⟩

/-- Finite form of the product formula for additive characters. -/
lemma prod_ψ (s : Finset Row) (h : none ∈ s) (x : ℚ)
    (hx : ∀ p : Nat.Primes, some p ∉ s → ‖(x : ℚ_[p])‖ ≤ 1) :
    ∏ r ∈ s, ψ r x = 1 := by
  let t := s.eraseNone
  choose r hr using fun p : Nat.Primes => exists_slice (p := p) x
  -- At q only the q-slice can have a denominator divisible by q.
  have integral (q : Nat.Primes) : ‖((x - ∑ p ∈ t, r p : ℚ) : ℚ_[q])‖ ≤ 1 := by
    have away (u : Finset Nat.Primes) (hu : q ∉ u) : ‖((∑ p ∈ u, r p : ℚ) : ℚ_[q])‖ ≤ 1 := by
      rw [Rat.cast_sum]
      exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p hp =>
        (hr p).2 q (ne_of_mem_of_not_mem hp hu).symm
    rw [Rat.cast_sub]
    by_cases hq : q ∈ t
    · rw [← Finset.add_sum_erase t r hq, Rat.cast_add, ← sub_sub]
      exact minus (hr q).1 (away _ (Finset.notMem_erase _ _))
    exact minus (hx q (mt Finset.mem_eraseNone.mpr hq)) (away t hq)
  have hs : Finset.insertNone t = s :=
    (Finset.insertNone_eraseNone s).trans (Finset.insert_eq_of_mem h)
  rw [← hs, Finset.prod_insertNone]
  change ej x * ∏ p ∈ t, low (p := p) x = 1
  simp_rw [fun p => (hr p).value]
  rw [Finset.prod_inv_distrib, ← map_sum_eq_prod, ← Rat.cast_sum,
    ← div_eq_mul_inv, ← ej.map_sub_eq_div, ← Rat.cast_sub, ej_rat']
  exact integral
