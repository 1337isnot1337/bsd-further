/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Gem
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module Finset

namespace Loop

/-- The last e indices give distinct powers of the primitive e-th root. -/
lemma tail_inj (L : Loop p) :
    Set.InjOn (fun n => L.lamp ^ n) ↑(Ioc L.d L.cut) := by
  intro i hi j hj he
  obtain ⟨il, iu⟩ := mem_Ioc.mp hi
  obtain ⟨jl, ju⟩ := mem_Ioc.mp hj
  have eq : i ≡ j [MOD L.e] := by
    rw [L.lamp_prim.eq_orderOf]
    exact (L.lamp_prim.isOfFinOrder L.ne).pow_eq_pow_iff_modEq.mp he
  rw [L.cut_eq] at iu ju
  exact le_antisymm
    (eq.le_of_lt_add (iu.trans_lt (Nat.add_lt_add_right jl L.e)))
    (eq.symm.le_of_lt_add (ju.trans_lt (Nat.add_lt_add_right il L.e)))

/-- Paying only for prime-to-p indices is no more expensive than paying for
the last e (each index ≤d can be charged to its p-multiple). -/
lemma tail_cost (L : Loop p) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ c (n*p)) :
    ∑ n ∈ Ioc 0 L.cut with ¬(p : ℕ) ∣ n, c n ≤ ∑ n ∈ Ioc L.d L.cut, c n := by
  have hd : L.d ≤ L.cut := (Nat.le_add_right L.d L.e).trans_eq L.cut_eq.symm
  apply le_of_add_le_add_left (a := ∑ n ∈ Ioc 0 L.d, c n)
  rw [sum_Ioc_consecutive c (Nat.zero_le _) hd]
  refine le_trans ?_ (sum_filter_add_sum_filter_not (Ioc 0 L.cut) (fun n => (p : ℕ) ∣ n) c).le
  refine add_le_add ?_ le_rfl
  refine sum_le_sum_of_injOn (fun n => n * (p : ℕ))
    (fun _ _ _ _ e => mul_right_cancel₀ p.2.ne_zero e) ?_ (fun n _ => hc n)
    (fun _ _ _ => Nat.zero_le _)
  intro k hk
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
  obtain ⟨npos, le⟩ := mem_Ioc.mp hn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos npos p.2.pos, Nat.mul_le_mul_right _ le⟩,
    dvd_mul_left _ _⟩

end Loop

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

local notation "B" => M →ₗ[F p] F p

variable (D : Dust p M)

variable [Finite M]

lemma cost_total :
    ∑ n ∈ Ioc 0 D.L.cut with ¬(p : ℕ) ∣ n, D.cost n ≤ finrank (F p) M := by
  classical
  refine (D.L.tail_cost D.cost D.cost_frob).trans ?_
  -- Index the independent eigenspaces directly by the last e grades.
  have indep := (D.op (tau p)).eigenspaces_iSupIndep.comp D.L.tail_inj.injective
  rw [← Finset.sum_coe_sort]
  unfold cost
  rw [← Module.finrank_directSum]
  have bound := LinearMap.finrank_le_finrank_of_injective indep.dfinsupp_lsum_injective
  rw [finrank_linearMap_self, finrank_linearMap_self] at bound
  exact bound

def Bare (x : G p → M) : Prop := D.Fleck x ∧ ∀ g : D.L.H, x g = 0

omit [Finite M] in
lemma bare_terminal {x} (hx : D.Layer (D.L.Depth (D.L.cut+1)) x) : D.Bare x := by
  refine ⟨hx.1,fun g => (forall_dual_apply_eq_zero_iff (F p) _).mp (fun b => ?_)⟩
  apply congrFun (_ : D.ray x b = 0) g
  obtain ⟨r,hr,h⟩ := hx.2 b
  apply D.L.terminal
  refine ⟨r,hr,h.trans ?_⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg D.L.q_pos.le _) D.L.q_lt.le

lemma pay_tail {m} (endgame : Thin p m (Subtype D.Bare)) {a} (ha : a ≤ D.L.cut) :
    Thin p ((∑ n ∈ Ioc a D.L.cut with ¬(p : ℕ) ∣ n, D.cost n) + m)
      (Subtype (D.Layer (D.L.Depth (a+1)))) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [Ioc_self,filter_empty,sum_empty,zero_add]
    exact thin_sub endgame (fun _ => D.bare_terminal)
  | of_succ a ha ih =>
    rw [← insert_Ioc_add_one_left_eq_Ioc (show a < D.L.cut from ha), filter_insert]
    by_cases hd : (p : ℕ) ∣ a+1
    · rw [ite_eq_right (not_not.mpr hd)]
      exact thin_sub ih (fun _ h => ⟨h.1,fun b => D.L.deeper_divisible (Nat.succ_pos _) hd (h.2 b)⟩)

    · rw [ite_eq_left hd, sum_insert (by simp), add_assoc]
      exact D.pay_gem hd ih

lemma pay_all {m n} (endgame : Thin p m (Subtype D.Bare))
    (top : Thin p n (Subtype D.Top)) :
    Thin p (n + (finrank (F p) M + m)) (Subtype D.Fleck) :=
  D.pay_entry top
    (thin_mono (D.pay_tail endgame (Nat.zero_le _)) (Nat.add_le_add_right D.cost_total _))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
