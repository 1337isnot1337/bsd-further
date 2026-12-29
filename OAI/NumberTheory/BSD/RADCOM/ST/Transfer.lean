/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transfer log-window densities down finite quotients. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Chebot

open Filter MeasureTheory Topology
open scoped Classical

variable {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]

def hits (f : Nat.Primes → G) (g : G) (p : Nat.Primes) : ℝ :=
  ∑ x : G, if x⁻¹ * f p * x = g then pWeight p else 0

lemma hits_nonneg (f : Nat.Primes → G) (g : G) (p) : 0 ≤ hits f g p :=
  Finset.sum_nonneg fun _ _ => by split <;> simp [(pWeight_pos p).le]

lemma total (f : Nat.Primes → G) (p) :
    ∑ g, hits f g p = Fintype.card G * pWeight p := by
  unfold hits
  rw [Finset.sum_comm]
  simp

variable {f : Nat.Primes → G} {t : Nat.Primes → H}

omit [Fintype G] in
private lemma fiber_card (r : H →* G) (hr : Function.Surjective r) (g : G) :
    (Finset.univ.filter fun h => r h = g).card = Nat.card r.ker := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hr g)

/-- Sum over the lifts of `g`, then group the conjugating elements by their images under `r`. -/
private lemma fibers (r : H →* G) (hr : Function.Surjective r)
    (comm : ∀ p, r (t p) = f p) (g : G) (p : Nat.Primes) :
    ∑ h with r h = g, hits t h p = (Nat.card r.ker : ℝ) * hits f g p := by
  let weight (x : G) := if x⁻¹ * f p * x = g then pWeight p else 0
  calc
    _ = ∑ x : H, weight (r x) := by
      unfold hits
      rw [Finset.sum_comm]
      simp [weight, comm]
    _ = ∑ x : G, ∑ y with r y = x, weight x :=
      (Finset.sum_fiberwise' Finset.univ r weight).symm
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, fiber_card r hr]
      exact (Finset.mul_sum Finset.univ weight (Nat.card r.ker : ℝ)).symm

/-- At most one missing element in a fiber costs at most one unit of density. -/
lemma approximate (r : H →* G) (hr : Function.Surjective r) (bad : H → Prop)
    (comm : ∀ p, r (t p) = f p)
    (unique : ∀ h k, bad h → bad k → r h = r k → h = k)
    (good : ∀ h, ¬ bad h → LogDensity (hits t h) 1)
    (g : G) :
    ∃ (m : ℝ) (w : Nat.Primes → ℝ), (Nat.card r.ker : ℝ) - 1 ≤ m ∧
      LogDensity w m ∧ ∀ p, w p ≤ (Nat.card r.ker : ℝ) * hits f g p := by
  let F := Finset.univ.filter fun h => r h = g
  let S := F.filter fun h => ¬bad h
  refine ⟨_, _, ?_, LogDensity.sum (t := S) (fun h hh => good h (Finset.mem_filter.mp hh).2), ?_⟩
  · have small : (F.filter bad).card ≤ 1 := by
      refine Finset.card_le_one_iff.mpr fun {a b} ha hb => ?_
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact unique a b ha.2 hb.2 (ha.1.trans hb.1.symm)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, sub_le_iff_le_add, ← fiber_card r hr g]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := F) bad).ge.trans
      ((Nat.add_le_add_right small _).trans_eq (Nat.add_comm ..))
  · intro p
    rw [← fibers r hr comm g p]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F) fun h _ _ =>
      hits_nonneg _ _ _

/-- The lower bounds on each class sum to the total mass. Thus none
can be strict, even if they were obtained from different quotients. -/
lemma exact_density (pnt : LogDensity pWeight 1)
    (h : ∀ g : G, ∀ N : ℕ, ∃ (k m : ℝ) (w : Nat.Primes → ℝ),
      N < k ∧ k - 1 ≤ m ∧ LogDensity w m ∧ ∀ p, w p ≤ k * hits f g p)
    (g : G) : LogDensity (hits f g) 1 := by
  intro s hm hb h0
  rw [mul_one]
  let v := volume.real s
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  let A (i : G) (x : ℝ) := ∑ p ∈ logWindow x s, hits f i p
  have lower (i : G) (d : ℝ) (hd : d < v) : ∀ᶠ x in atTop, d < A i x := by
    obtain ⟨N,hN⟩ := exists_nat_gt (v / (v - d))
    obtain ⟨k,m,w,hk,hl,hw,he⟩ := h i N
    have kp : 0 < k := (Nat.cast_nonneg N).trans_lt hk
    have lt := (div_lt_iff₀ (sub_pos.mpr hd)).mp (hN.trans hk)
    have b : k * d < v * m := by nlinarith only [lt, mul_le_mul_of_nonneg_left hl hv]
    filter_upwards [(hw hm hb h0).eventually (lt_mem_nhds b)] with x hx
    apply (mul_lt_mul_iff_right₀ kp).mp
    apply lt_of_lt_of_le hx
    unfold A
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => he p)
  refine tendsto_order.mpr ⟨lower g, fun b hb' => ?_⟩
  let n : ℝ := Fintype.card G
  have hp : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  -- Subtract a common lower bound. The excess of one class is at most the total excess.
  let d := v - (b - v) / n
  have hd : d < v := sub_lt_self _ (div_pos (sub_pos.mpr hb') hp)
  have room : n * v < n * d + (b - d) := by
    have e : n * (v - d) = b - v := by
      unfold d
      rw [sub_sub_cancel, mul_div_cancel₀ _ hp.ne']
    linarith
  have u := (pnt hm hb h0).const_mul n
  rw [mul_one] at u
  filter_upwards [u.eventually (gt_mem_nhds room), eventually_all.mpr fun i => lower i d hd]
    with x hx hi
  have hsum := Finset.single_le_sum (f := fun i => A i x - d)
    (fun i _ => sub_nonneg.mpr (hi i).le) (Finset.mem_univ g)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show ∑ i, A i x = n * ∑ p ∈ logWindow x s, pWeight p by
      unfold A; rw [Finset.sum_comm, Finset.mul_sum]; simp only [total, n]] at hsum
  change A g x < b
  change n * _ < _ at hx
  linarith

end OAI.NumberTheory.BSD.RADCOM.Chebot
