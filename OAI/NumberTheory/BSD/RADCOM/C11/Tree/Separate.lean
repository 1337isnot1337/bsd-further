/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Multiset

variable {S : Type*} [AddCommMonoid S] [SplitRel S]

namespace GradesTo

/-- Simultaneously supplement leaves, substitute new grades there, and scale tree. -/
lemma substitute {ι : Type*} {f : ι → S} {A : S} {t : Multiset ι}
    (h : GradesTo A (t.map f)) (n : ℕ)
    (B : ι → S) (v : ι → Multiset S)
    (hs : ∀ i, GradesTo (n • f i + B i) (v i)) :
    GradesTo (n • A + (t.map B).sum) (t.map v).sum := by
  refine induction_map h (fun X u =>
    GradesTo (n • X + (u.map B).sum) (u.map v).sum) ?_ ?_ ?_
  · simpa only [Multiset.map_zero, sum_zero, smul_zero, add_zero] using nil (S := S)
  · intro i
    simpa only [map_singleton, sum_singleton] using hs i
  · intro X Y Z u r h _ _ l k
    simp only [Multiset.map_add, sum_add]
    exact .split ((h.nsmul n).add (.trivial _ _)) l k

/-- Specialization substituting k equal-context leaves and refining other
leaves into copies of themselves. -/
lemma holes {A X : S} {t : Multiset S} {k : ℕ}
    (h : GradesTo A (t + k • {X}))
    (n : ℕ) {B : S} {v : Multiset S}
    (hs : GradesTo (n • X + B) v) :
    GradesTo (n • A + k • B) (n • t + k • v) := by
  -- Mark just the chosen occurrences of X, leaving any others in t unchanged.
  let u : Multiset (Option S) := t.map some + k • {none}
  let read (i : Option S) := i.elim X id
  have hu : GradesTo A (u.map read) := by
    simpa [u, read, Multiset.map_nsmul, Function.comp_def] using h
  have sub := hu.substitute n (fun i => i.elim B (fun _ => 0))
    (fun i => i.elim v (fun x => n • {x})) (by
      rintro (_ | x)
      · exact hs
      · simpa [read] using (single x).nsmul n)
  simpa [u, Multiset.map_nsmul, Function.comp_def, sum_nsmul, sum_map_nsmul,
    sum_map_singleton] using sub

lemma double {A X : S} {t v : Multiset S}
    (h : GradesTo A (t + {X})) (hs : GradesTo (X + X) v) :
    GradesTo (A + A) (t + t + v) := by
  rw [← one_nsmul ({X} : Multiset S)] at h
  simpa only [two_nsmul, one_nsmul, add_zero] using
    h.holes 2 (B := 0) (v := v) (by simpa only [two_nsmul, add_zero] using hs)

/-! ## Reachability API -/

variable {ι : Type*} (root : S) (f : ι → S)

/-- Label i occurs as a leaf in some tree starting at copies of root. -/
def Reaches (i : ι) : Prop := ∃ n : ℕ, ∃ t : Multiset ι, GradesTo (n • root) (t.map f + {f i})

lemma reaches_root (i : ι) (h : f i = root) : Reaches root f i :=
  ⟨1, 0, by rw [one_nsmul, Multiset.map_zero, zero_add, h]; exact single _⟩

variable {root f}

lemma Reaches.pencil {i j k : ι} (hi : Reaches root f i)
    (hs : Splits (f i + f i) (f j) (f k)) :
    Reaches root f j ∧ Reaches root f k := by
  obtain ⟨n, t, ht⟩ := hi
  have h := ht.double (two hs)
  refine ⟨⟨n+n, t+t+{k}, ?_⟩, ⟨n+n, t+t+{j}, ?_⟩⟩
  all_goals
    rw [add_nsmul, Multiset.map_add, Multiset.map_add, map_singleton]
    simpa only [add_assoc, add_comm, add_left_comm] using h

/-! ## Zorn argument -/

variable (root f) in
def Feasible (v : ι → ℝ) : Prop :=
  ∀ (t : Multiset ι) (n : ℕ), GradesTo (n • root) (t.map f) → 0 ≤ (t.map v).sum

private lemma lower {c : ι → ℝ} (hr : ∀ i, Reaches root f i)
    (D : Set (ι → ℝ)) (sub : D ⊆ {v | Feasible root f v ∧ v ≤ c})
    (chain : IsChain (fun v w => w ≤ v) D) (y) (hy : y ∈ D) :
    ∃ m ∈ {v | Feasible root f v ∧ v ≤ c}, ∀ v ∈ D, m ≤ v := by
  have : Nonempty D := ⟨⟨y,hy⟩⟩
  have : IsDirected D (· ≥ ·) := ⟨fun u v => by
    rcases chain.total u.2 v.2 with h | h
    · exact ⟨v, h, le_rfl⟩
    · exact ⟨u, le_rfl, h⟩⟩
  have bd (i : ι) : BddBelow (Set.range fun v : D => v.val i) := by
    obtain ⟨n, t, ht⟩ := hr i
    refine ⟨-(t.map c).sum, ?_⟩
    rintro _ ⟨v, rfl⟩
    obtain ⟨hF, hle⟩ := sub v.2
    have h := hF (t + {i}) n (by rw [Multiset.map_add, map_singleton]; exact ht)
    rw [Multiset.map_add, map_singleton, sum_add, sum_singleton] at h
    linarith only [h, sum_map_le_sum_map (s := t) v.val c (fun j _ => hle j)]
  let m i := ⨅ v : D, v.val i
  have mle (v) (hv : v ∈ D) : m ≤ v := fun i => ciInf_le (bd i) ⟨v,hv⟩
  refine ⟨m, ⟨?_, (mle y hy).trans (sub hy).2⟩, mle⟩
  intro t n ht
  have lim : Filter.Tendsto (fun v : D => (t.map v.val).sum) Filter.atBot
      (nhds (t.map m).sum) := by
    clear ht
    induction t using Multiset.induction with
    | empty => simp
    | cons i t ih =>
      simp only [map_cons, sum_cons]
      exact (tendsto_atBot_ciInf (f := fun v : D => v.val i) (fun x y h => (show x.val ≤ y.val from h) i) (bd i)).add ih
  exact ge_of_tendsto lim (Filter.Eventually.of_forall fun v => (sub v.2).1 t n ht)

private lemma minimal (hr : ∀ i, Reaches root f i)
    {c : ι → ℝ} (hc : Feasible root f c) :
    ∃ v ≤ c, Minimal (Feasible root f) v := by
  let D := {v | Feasible root f v ∧ v ≤ c}
  have hz : ∃ v ≤ c, Minimal (fun v => v ∈ D) v :=
    zorn_le_nonempty₀ (α := (ι → ℝ)ᵒᵈ) D (lower hr) c ⟨hc, le_rfl⟩
  obtain ⟨v, hvc, hv, hm⟩ := hz
  exact ⟨v, hvc, hv.1, fun _ hw h => hm ⟨hw, h.trans hvc⟩ h⟩

variable {v : ι → ℝ}

/-- A minimal price also pays for a multiset of inputs, even in the presence of
free copies of the root. For the induction step, charge one label the output
price per copy minus the cost of the other inputs. A tree violating feasibility
at that price would, by substitution at every such leaf, violate the induction
hypothesis for the remaining inputs. -/
private lemma pay (hv : Minimal (Feasible root f) v)
    (s : Multiset ι) (n k : ℕ) (t : Multiset ι)
    (h : GradesTo (n • root + k • (s.map f).sum) (t.map f)) :
    (k : ℝ) * (s.map v).sum ≤ (t.map v).sum := by
  classical
  induction s using Multiset.induction generalizing n k t with
  | empty =>
    simp only [Multiset.map_zero, sum_zero, smul_zero, add_zero, mul_zero] at h ⊢
    exact hv.1 t n h
  | cons i s ih =>
    rw [map_cons, sum_cons, smul_add, add_left_comm] at h
    rw [map_cons, sum_cons]
    by_cases hk : k = 0
    · subst k
      simp only [zero_smul, zero_add, add_zero, Nat.cast_zero, zero_mul] at h ⊢
      exact hv.1 t n h
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    let p := (t.map v).sum / k - (s.map v).sum
    by_contra! bad
    have hp : p < v i := by
      unfold p
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hk', mul_comm _ (k : ℝ)]
      exact bad
    let w := Function.update v i p
    have wi : w i = p := Function.update_self ..
    have infeasible : ¬ Feasible root f w := fun hw =>
      hp.not_ge ((hv.2 hw (update_le_self_iff.mpr hp.le)) i |>.trans_eq wi)
    unfold Feasible at infeasible
    push Not at infeasible
    obtain ⟨r, d, hr, neg⟩ := infeasible
    let u := r.filter (fun j => ¬ j = i)
    let m := r.count i
    have hu : (u.map w).sum = (u.map v).sum :=
      congrArg Multiset.sum (Multiset.map_congr rfl fun j hj =>
        Function.update_of_ne (mem_filter.mp hj).2 ..)
    have eq : r = u + m • {i} := by
      rw [add_comm, nsmul_singleton, ← filter_eq']
      exact (filter_add_not _ _).symm
    rw [eq, Multiset.map_add, Multiset.map_nsmul, map_singleton] at hr neg
    rw [sum_add, hu, sum_nsmul, sum_singleton, wi, nsmul_eq_mul] at neg
    have sub := hr.holes k h
    rw [smul_add, ← add_assoc, ← mul_smul, ← mul_smul, ← mul_smul, ← add_smul] at sub
    have bound := ih (k * d + m * n) (m * k) (k • u + m • t) (by
      rw [Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul]
      exact sub)
    rw [Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul, sum_add, sum_nsmul,
      sum_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul] at bound
    have kp : (k : ℝ) * p = (t.map v).sum - k * (s.map v).sum := by
      unfold p
      rw [mul_sub, mul_div_cancel₀ _ hk'.ne']
    linarith only [bound, mul_lt_mul_of_pos_left neg hk', congrArg (fun x => (m : ℝ) * x) kp]

private lemma move_minimal (hv : Minimal (Feasible root f) v)
    {s t : Multiset ι} (h : GradesTo (s.map f).sum (t.map f)) :
    (s.map v).sum ≤ (t.map v).sum := by
  simpa using pay hv s 0 1 t (by simpa using h)

variable (f) in
def Monotone (v : ι → ℝ) : Prop :=
  ∀ (s t : Multiset ι), GradesTo (s.map f).sum (t.map f) → (s.map v).sum ≤ (t.map v).sum

lemma Monotone.le_of_eq (h : Monotone f v) {i j : ι} (hij : f i = f j) :
    v i ≤ v j := by
  simpa using h {i} {j} (by simpa [hij] using single (f j))

lemma Monotone.eq_of_eq (h : Monotone f v) {i j : ι} (hij : f i = f j) :
    v i = v j :=
  le_antisymm (h.le_of_eq hij) (h.le_of_eq hij.symm)

lemma Monotone.pencil (h : Monotone f v) {i j k : ι} (s : Splits (f i + f i) (f j) (f k)) :
    v i + v i ≤ v j + v k := by
  simpa using h ({i} + {i}) ({j} + {k}) (by simpa using two s)

theorem separation
    [Zero ι] (hr : ∀ i, Reaches (f 0) f i) {c : ι → ℝ} (hz : c 0 = 0) (hc : Feasible (f 0) f c)
    : ∃ v ≤ c, v 0 = 0 ∧ Monotone f v := by
  obtain ⟨v, le, hv⟩ := minimal hr hc
  refine ⟨v, le, le_antisymm ((le 0).trans_eq hz) ?_, fun _ _ h => move_minimal hv h⟩

  simpa using hv.1 {0} 1 (by simpa only [map_singleton, one_nsmul] using single (f 0))

end GradesTo
end OAI.NumberTheory.BSD.RADCOM.C11
