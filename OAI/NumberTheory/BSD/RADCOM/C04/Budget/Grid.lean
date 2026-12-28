/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Budget.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TautoSet
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Submodularity bound on a finite grid

A dimension-free estimate: if each coordinate partition has low
submodularity defect, then every binary partition does. Induct on the
free part U of an interval [A, A ∪ U], splitting at one coordinate fiber.
Then we descend syntactic budgets to costs on the grid.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Budget
open Set

variable {I J : Type*}

@[expose]
public def fiber (i : I) (j : J) : Set (I → J) := {g | g i = j}

namespace Partition
public structure Normal {Ω : Type*} (f : Set Ω → ℝ) : Prop where
  empty : f ∅ = 0
  submod (s t) : f (s ∪ t) + f (s ∩ t) ≤ f s + f t

variable [Fintype I] [Fintype J]

/-- The grid submodularity estimate. -/
def Good (f : Set (I → J) → ℝ) : Prop :=
  ∀ s, f s + f sᶜ ≤ f univ + 2 * ∑ i, ((∑ j, f (fiber i j)) - f univ)

variable {f g : Set (I → J) → ℝ}

theorem Good.add (hf : Good f) (hg : Good g) : Good (fun s => f s + g s) := by
  intro s
  simp_rw [Finset.sum_add_distrib, add_sub_add_comm _ _ (f univ), Finset.sum_add_distrib]
  linear_combination hf s + hg s

/-- On the interval [A, A ∪ U], evaluate an event relative to the cost of A. -/
private def intervalCost (f : Set (I → J) → ℝ) (A U t : Set (I → J)) :=
  f (A ∪ (U ∩ t)) - f A

/-- Cut the interval at the complement of a coordinate fiber. Submodularity
bounds the error on both sides of any binary partition by the error on this
one fiber, paid for by the sum over coordinates. -/
private theorem good_split (hf : Normal f) (A U) (i : I) (j : J) :
    let b := (fiber i j)ᶜ
    Good (intervalCost f A (U ∩ b)) → Good (intervalCost f (A ∪ (U ∩ b)) (U ∩ bᶜ)) →
      Good (intervalCost f A U) := by
  intro b hl hr
  let g := intervalCost f A U
  have sub (s t) : g (s ∪ t) + g (s ∩ t) ≤ g s + g t := by
    have h := hf.submod (A ∪ (U ∩ s)) (A ∪ (U ∩ t))
    rw [show (A ∪ (U ∩ s)) ∪ (A ∪ (U ∩ t)) = A ∪ (U ∩ (s ∪ t)) by tauto_set,
      ← union_inter_distrib_left, inter_inter_inter_comm, inter_self] at h
    unfold g intervalCost
    linear_combination h
  let e t := g t + g b - (g (b ∪ t) + g (b ∩ t))
  have en t : 0 ≤ e t := sub_nonneg.mpr ((sub b t).trans_eq (add_comm ..))
  have bound t : e t ≤ ∑ i, ∑ j, e (fiber i j) := by
    have h := sub (b ∩ t) (bᶜ ∩ t)
    have k := sub (b ∪ t) bᶜ
    rw [show (b ∩ t) ∪ (bᶜ ∩ t) = t by tauto_set,
      show (b ∩ t) ∩ (bᶜ ∩ t) = b ∩ bᶜ by tauto_set] at h
    rw [show (b ∪ t) ∪ bᶜ = b ∪ bᶜ by tauto_set,
      show (b ∪ t) ∩ bᶜ = bᶜ ∩ t by tauto_set] at k
    calc
      e t ≤ e bᶜ := by unfold e; linear_combination h + k
      _ = e (fiber i j) := by simp [b]
      _ ≤ ∑ j, e (fiber i j) :=
        Finset.single_le_sum (fun j _ => en (fiber i j)) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (fun k _ =>
        Finset.sum_nonneg fun j _ => en (fiber k j)) (Finset.mem_univ i)
  have he : Good e := by
    intro s
    have top : e univ = 0 := by simp [e]
    simpa only [top, zero_add, sub_zero, two_mul] using add_le_add (bound s) (bound sᶜ)
  -- The two interval costs and their submodularity error recover the original cost.
  have recover : (fun t => e t +
      (intervalCost f A (U ∩ b) t + intervalCost f (A ∪ (U ∩ b)) (U ∩ bᶜ) t)) = g := by
    funext t
    unfold e g intervalCost
    rw [inter_assoc U b t, show A ∪ (U ∩ b) ∪ (U ∩ bᶜ ∩ t) = A ∪ (U ∩ (b ∪ t)) by tauto_set]
    ring
  change Good g
  rw [← recover]
  exact he.add (hl.add hr)

private theorem good_interval (hf : Normal f) (U A) : Good (intervalCost f A U) := by
  classical
  induction U using WellFoundedLT.induction generalizing A with
  | ind U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [Good, intervalCost]
    by_cases hs : U ⊆ {x}
    · rw [hs.antisymm (singleton_subset_iff.mpr hx)]
      let g := intervalCost f A {x}
      have at_x t : g t = if x ∈ t then g univ else 0 := by
        by_cases h : x ∈ t <;> simp [g, intervalCost, h]
      have rows i : ∑ j, g (fiber i j) = g univ := by
        rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _)]
        · exact (at_x _).trans (ite_eq_left rfl)
        · intro j _ ne
          exact (at_x _).trans (ite_eq_right fun h => ne (Eq.symm h))
      change Good g
      intro s
      rw [at_x s, at_x sᶜ]
      by_cases h : x ∈ s <;> simp [rows, h]
    obtain ⟨y, hy, ne⟩ := not_subset.mp hs
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show y ≠ x from ne)
    have hx' : x ∉ (fiber i (x i))ᶜ := notMem_compl_iff.mpr rfl
    have hy' : y ∈ (fiber i (x i))ᶜ := hi
    exact good_split hf A U i (x i)
      (ih _ ⟨inter_subset_left, fun h => hx' (h hx).2⟩ _)
      (ih (U ∩ (fiber i (x i))ᶜᶜ) ⟨inter_subset_left, fun h => (h hy).2 hy'⟩ _)

public theorem grid (hf : Normal f) (s : Set (I → J))
    : f s + f sᶜ ≤ f univ + 2 * ∑ i, ((∑ j, f (fiber i j)) - f univ) := by
  simpa [intervalCost, hf.empty] using good_interval hf univ ∅ s

end Partition

@[expose]
public def Term.event : Term I J → Set (I → J) := Term.eval ∅ univ fiber

namespace Term

theorem exists_singleton [Fintype I] (x : I → J) : ∃ t : Term I J, t.event = {x} := by
  classical
  have h (s : Finset I) : ∃ t : Term I J, t.event = {y | ∀ i ∈ s, y i = x i} := by
    induction s using Finset.induction_on with
    | empty => exact ⟨.top, show univ = _ by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨.inf (.atom i (x i)) t, ?_⟩
      change fiber i (x i) ∩ t.event = _
      rw [ht]
      ext
      simp [fiber]
  obtain ⟨t, ht⟩ := h Finset.univ
  refine ⟨t, ht.trans ?_⟩
  ext
  simp [funext_iff]

public theorem exists_event [Fintype I] [Fintype J] (s : Set (I → J))
    : ∃ t : Term I J, t.event = s := by
  classical
  have h : s.Finite := s.toFinite
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨.bot, rfl⟩
  | @insert x s _ _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := exists_singleton x
    exact ⟨.sup u t, show u.event ∪ t.event = _ by rw [hu, ht, singleton_union]⟩

end Term

namespace Law
variable {b : Term I J → ℝ}

def push (b : Term I J → ℝ) (s : Set (I → J)) : ℝ :=
  sInf {x | ∃ t : Term I J, t.event = s ∧ b t = x}

theorem push_le (hn : ∀ t, 0 ≤ b t) (t : Term I J) : push b t.event ≤ b t := by
  refine csInf_le ?_ ⟨t, rfl, rfl⟩
  exact ⟨0, by rintro _ ⟨u, _, rfl⟩; exact hn _⟩

theorem le_push [Fintype I] [Fintype J] {s x} (h : ∀ t : Term I J, t.event = s → x ≤ b t)
    : x ≤ push b s := by
  obtain ⟨t, rfl⟩ := Term.exists_event s
  refine le_csInf ⟨_, t, rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

variable [Fintype J] (hb : Law b) (hn : ∀ t, 0 ≤ b t)
include hb hn

theorem push_normal [Fintype I] : Partition.Normal (push b) where
  empty := le_antisymm ((push_le hn .bot).trans hb.bot.le) (le_push fun _ _ => hn _)
  submod s t := by
    rw [← sub_le_iff_le_add]
    apply le_push
    rintro u rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply le_push
    rintro v rfl
    rw [sub_le_iff_le_add']
    exact (add_le_add (push_le hn (u.sup v)) (push_le hn (u.inf v))).trans (hb.submod u v)

theorem push_sum (i : I) (l : List J) (t : Term I J) (ht : t.event = univ)
    : (l.map (fun j => push b (fiber i j) - b (.atom i j))).sum
        + b (l.foldl (fun u j => u.sup (.atom i j)) t)
      ≤ b t := by
  induction l generalizing t with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldl_cons, add_assoc]
    have e1 : (t.sup (.atom i j)).event = univ := by
      change t.event ∪ fiber i j = _
      rw [ht, univ_union]
    have e2 : (t.inf (.atom i j)).event = fiber i j := by
      change t.event ∩ fiber i j = _
      rw [ht, univ_inter]
    refine (add_le_add le_rfl (ih _ e1)).trans ?_
    have h := push_le hn (t.inf (.atom i j))
    rw [e2] at h
    linear_combination h + hb.submod t (.atom i j)

variable [Fintype I]

theorem push_defect (i : I) : (∑ j, push b (fiber i j)) - push b univ ≤ defect b i := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  apply le_push
  intro t ht
  have h := push_sum hb hn i Finset.univ.toList t ht
  change _ + b (t.cover i) ≤ _ at h
  rw [hb.cover, Finset.sum_map_toList, Finset.sum_sub_distrib] at h
  unfold defect
  linear_combination h

/--
Final budget inequality, for a quantity bounded above by the syntactic
cost of every term representing the event.
-/
public theorem grid {s : Set (I → J)} {x : ℝ} (h : ∀ t : Term I J, t.event = s → x ≤ b t)
    : x ≤ b .top + 2 * ∑ i, defect b i :=
  calc
    x ≤ push b s := le_push h
    _ ≤ push b s + push b sᶜ := le_add_of_nonneg_right (le_push fun _ _ => hn _)
    _ ≤ _ :=
      (Partition.grid (push_normal hb hn) s).trans <| add_le_add (push_le hn .top) <|
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => push_defect hb hn i) zero_le_two

end Law
end OAI.NumberTheory.BSD.RADCOM.C04.Budget
