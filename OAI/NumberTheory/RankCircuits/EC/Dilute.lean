/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Place.Divisor

/-!
# Selecting almost-disjoint divisors

Averaging trick for the collision layout. Given a random family
of nonnegative divisors, each degree at most U, trim away clashes.
Lose degree only on the pair overlaps. To bound expected loss,
vary randomness preserving one divisor while diluting support
of the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Dilute

open Fintype

variable {K : Type*} [Field K] [NumberField K] {S T : Type*} [Fintype S] [Fintype T]

/-- U clears S copies of expected degree. -/
def Light (S : Type*) [Fintype S] (U : ℝ) (x : T → Divisor K) : Prop :=
  (card S : ℝ) * (∑ t, (x t).deg) ≤ card T * U

variable (S) {U : ℝ} {x y : T → Divisor K}

lemma light_disjoint (up : 0 ≤ U)
    (disjoint : ∀ t v, 0 < x t v → 0 < y t v → False) :
    Light S U (fun t ↦ x t ⊓ y t) := by
  unfold Light
  refine (mul_nonpos_of_nonneg_of_nonpos (by positivity) (Finset.sum_nonpos fun t _ ↦ ?_)).trans
    (by positivity)
  suffices x t ⊓ y t ≤ 0 by simpa using Divisor.deg_mono this
  intro v
  rw [Divisor.zero_apply,Divisor.inf_apply]
  exact not_lt.mp fun h ↦ disjoint t v (lt_min_iff.mp h).1 (lt_min_iff.mp h).2

lemma light_swing [Nonempty S]
    (xd : ∀ t, (x t).deg ≤ U)
    (spin : S → Equiv.Perm T)
    (fixed : ∀ s t, x (spin s t) = x t)
    (rare : ∀ t v s r, 0 < y (spin s t) v → 0 < y (spin r t) v → s = r) :
    Light S U (fun t ↦ x t ⊓ y t) := by
  have part (t) : (∑ s, x (spin s t) ⊓ y (spin s t)) ≤ x t := by
    intro v
    obtain ⟨s,max⟩ := Finite.exists_max (fun s ↦ y (spin s t) v)
    rw [Divisor.sum_apply]
    refine (Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ {s}) ?_).trans ?_
    · intro r _ ne
      rw [Divisor.inf_apply]
      exact min_le_of_right_le (not_lt.mp fun h ↦ ne (Finset.mem_singleton.mpr
        (rare t v r s h (h.trans_le (max r)))))
    · rw [Finset.sum_singleton, fixed]
      exact inf_le_left (α := Divisor K) v
  unfold Light
  calc
    _ = ∑ s, ∑ t, (x (spin s t) ⊓ y (spin s t)).deg := by
      simp only [show ∀ s, (∑ t, (x (spin s t) ⊓ y (spin s t)).deg) = _ from
          fun s ↦ Equiv.sum_comp (spin s) (fun t ↦ (x t ⊓ y t).deg),
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

    _ = ∑ t, (∑ s, x (spin s t) ⊓ y (spin s t)).deg := by
      rw [Finset.sum_comm]
      simp_rw [Divisor.deg_sum]
    _ ≤ ∑ _t : T, U := Finset.sum_le_sum fun t _ ↦
      (Divisor.deg_mono (part t)).trans (xd t)
    _ = _ := by simp

variable {I : Type*} [Fintype I]

/-- One sample controls the total loss on all listed edges. -/
lemma pick [Nonempty S] [Nonempty T] (z : I → T → Divisor K) (h : ∀ i, Light S U (z i)) :
    ∃ t, (∑ i, z i t).deg ≤ card I * U / card S := by
  have avg : (∑ t, card S * (∑ i, z i t).deg) ≤ ∑ _t : T, card I * U := by
    simp_rw [Divisor.deg_sum]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum (fun i _ ↦ h i)).trans_eq ?_
    simp [mul_left_comm]
  obtain ⟨t,_,e⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  exact ⟨t, (le_div_iff₀' (by positivity)).mpr e⟩

/-- Only listed edges can incur a loss. The vertex type itself need not be finite. -/
theorem trim {A : Type*} [Nonempty S] [Nonempty T]
    (d : A → T → Divisor K) (edge : I → A × A)
    (pos : ∀ a t, 0 ≤ d a t)
    (h : ∀ i, Light S U (fun t ↦ d (edge i).1 t ⊓ d (edge i).2 t)) :
    ∃ (t : T) (e : A → Divisor K),
      (∀ a, 0 ≤ e a) ∧ (∀ a, e a ≤ d a t)
        ∧ (∀ a, (d a t).deg ≤ (e a).deg + card I * U / card S)
        ∧ ∀ i v, 0 < e (edge i).1 v → 0 < e (edge i).2 v → False := by
  let z i t := d (edge i).1 t ⊓ d (edge i).2 t
  obtain ⟨t, ht⟩ := pick S z h
  have zp (i) : 0 ≤ z i t := le_inf (pos _ _) (pos _ _)
  let loss := ∑ i, z i t
  have lp : 0 ≤ loss := Finset.sum_nonneg fun i _ ↦ zp i
  let e a := (d a t - loss) ⊔ 0
  refine ⟨t, e, fun _ ↦ le_sup_right, fun a ↦ sup_le (sub_le_self _ lp) (pos _ _), ?_, ?_⟩
  · intro a
    have c : (d a t).deg ≤ (e a + loss).deg := Divisor.deg_mono (sub_le_iff_le_add.mp le_sup_left)
    rw [Divisor.deg_add] at c
    exact c.trans (add_le_add le_rfl ht)
  intro i v hi hj
  have l : z i t ≤ loss := Finset.single_le_sum (fun i _ ↦ zp i) (Finset.mem_univ _)
  simp [e] at hi hj
  exact (l v).not_gt (by simpa only [z, Divisor.inf_apply] using lt_min hi hj)

end OAI.NumberTheory.RankCircuits.EC.Dilute
