/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.InfiniteSum.Real
public import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Primitive

/-!
# Actor algebras have free frames

Assume a small commutative ring acts on a finite-rank object and
reflects units; also it contains uncountably many scalars. Then
every primitive polynomial takes a unit value (indeed all but
countably many scalar inputs do).

The sum of the lengths of the kernels of any finite family of
evaluations is at most the degree times the length of the object.
Indeed each additional common kernel lowers the permitted overlap by
one. Thus the lengths form a summable family with countable support.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Kernel

variable {C : Sheet} [C.Length] [C.Ranked] {W : C.Ob} {U : C.Cut}

variable {I : Type*} (a : I → W.End)

omit [C.Length] [C.Ranked] in
private theorem map_le_ker (comm : ∀ i j, Commute (a i) (a j)) (i j : I)
    (h : U ≤ (a j).arr.ker) : (a i).arr.map U ≤ (a j).arr.ker := by
  apply (Arr.map_eq_bot_iff _).mp
  · rw [← Arr.map_comp, ← Ob.Hom.arr_mul, (comm j i).eq, Ob.Hom.arr_mul, Arr.map_comp,
      (Arr.map_eq_bot_iff (h.trans (a j).arr.ker_le_full)).mpr h, Arr.map_bot]
  · simpa using (a i).arr.map_le_full U

omit [C.Ranked] in
/-- Charge each kernel by its length inside U. The indices in F already kill U,
so they use up one unit of the overlap allowance each. Splitting U along the
next operator gives the same allowance on its image and one less on its kernel. -/
private theorem sum_lengths
    (comm : ∀ i j, Commute (a i) (a j)) (d : ℕ)
    (overlap : ∀ F : Finset I, d < F.card → ∀ U, U ≤ W.full → (∀ i ∈ F, U ≤ (a i).arr.ker) → U = ⊥)
    (s F : Finset I) (dis : Disjoint s F) (hu : U ≤ W.full) (kill : ∀ i ∈ F, U ≤ (a i).arr.ker) :
    ∑ i ∈ s, len (U ⊓ (a i).arr.ker) ≤ (d - (F.card : ℝ)) * len U := by
  classical
  induction s using Finset.induction_on generalizing F U with
  | empty =>
    rw [Finset.sum_empty]
    rcases le_or_gt F.card d with h | h
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Cut.len_nonneg _)
    · rw [overlap F h U hu kill, Cut.len_bot, mul_zero]
  | @insert i s hi ih =>
    obtain ⟨hiF, hs⟩ := Finset.disjoint_insert_left.mp dis
    let Y := U ⊓ (a i).arr.ker
    let Z := (a i).arr.map U
    have hY := ih (insert i F) (Finset.disjoint_insert_right.mpr ⟨hi, hs⟩)
      (show Y ≤ W.full from inf_le_left.trans hu) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact inf_le_right
        · exact inf_le_left.trans (kill _ hj))
    have hZ := ih F hs (show Z ≤ W.full by simpa [Z] using (a i).arr.map_le_full U)
      (fun j hj => map_le_ker a comm i j (kill _ hj))
    have split (j : I) :
        len (U ⊓ (a j).arr.ker) ≤ len (Y ⊓ (a j).arr.ker) + len (Z ⊓ (a j).arr.ker) := by
      have le : (a i).arr.map (U ⊓ (a j).arr.ker) ≤ Z ⊓ (a j).arr.ker :=
        le_inf ((a i).arr.map_mono inf_le_left) (map_le_ker a comm i j inf_le_right)
      have r : len ((a i).arr.map (U ⊓ (a j).arr.ker)) =
          len (U ⊓ (a j).arr.ker) - len (Y ⊓ (a j).arr.ker) := by
        unfold Y
        rw [inf_right_comm U (a i).arr.ker]
        exact Arr.len_map (inf_le_left.trans (by simpa using hu))
      exact sub_le_iff_le_add'.mp (r ▸ len_mono le)
    have r : len Z = len U - len Y := Arr.len_map (by simpa using hu)
    rw [Finset.card_insert_of_notMem hiF, Nat.cast_add, Nat.cast_one] at hY
    rw [r] at hZ
    rw [Finset.sum_insert hi]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => split j) |>.trans ?_
    rw [Finset.sum_add_distrib]
    change len Y + _ ≤ _
    linarith only [hY, hZ]

/-- Bounded kernel overlap implies countable singular locus. -/
theorem countable_nonunits
    (comm : ∀ i j, Commute (a i) (a j))
    (d : ℕ)
    (overlap : ∀ F : Finset I, d < F.card → ∀ U, U ≤ W.full → (∀ i ∈ F, U ≤ (a i).arr.ker) → U = ⊥)
    : {i | ¬ IsUnit (a i)}.Countable := by
  have le (i : I) : (a i).arr.ker ≤ W.full := by simpa using (a i).arr.ker_le_full
  have h : Summable fun i => len (a i).arr.ker := by
    refine summable_of_sum_le (fun i => Cut.len_nonneg _) (c := d * len W.full) fun s => ?_
    simpa [inf_eq_right.mpr (le _)] using
      sum_lengths a comm d overlap s ∅ (by simp) le_rfl (by simp)
  refine h.countable_support.mono ?_
  intro i hi
  change len (a i).arr.ker ≠ 0
  intro hzero
  exact hi ((a i).isUnit_iff_iso.mpr (Arr.Mono.iso_of_le (Cut.len_eq_zero.mp hzero) (by simp)))

end Kernel

namespace ActorRing

variable {K A : Type*} [Field K] [CommRing A]
variable {C : Sheet} {W : C.Ob} (f : A →+* W.End) (ι : K →+* A)

private def ann (U : C.Cut) : Ideal A where
  carrier := {x | (f x).arr.map U = ⊥}
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hx hy
    rw [map_add, Ob.Hom.arr_add]
    exact le_bot_iff.mp ((Arr.map_add_le ..).trans (by simp [hx, hy]))
  zero_mem' := by simp
  smul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y hy
    rw [smul_eq_mul, map_mul, Ob.Hom.arr_mul, Arr.map_comp, hy, Arr.map_bot]

variable [C.Length] [C.Ranked]

theorem primitive_countable
    (reflect : ∀ a, IsUnit (f a) → IsUnit a)
    (p : Polynomial A) (h : Ideal.span (Set.range p.coeff) = ⊤)
    : {t | ¬ IsUnit (p.eval (ι t))}.Countable := by
  refine (Kernel.countable_nonunits
    (fun t => f (p.eval (ι t)))
    (fun _ _ => (Commute.all _ _).map f)
    p.natDegree ?_).mono (fun _ ht => mt (reflect _) ht)
  intro F hF U hu kill
  suffices ht : ann f U = ⊤ by
    have e : (f 1).arr.map U = ⊥ := show 1 ∈ ann f U from ht.symm ▸ Submodule.mem_top
    simpa [Ob.map_id, inf_eq_left.mpr hu] using e
  by_contra g
  obtain ⟨M, m, hM⟩ := Ideal.exists_le_maximal _ g
  let q := Ideal.Quotient.mk M
  have hz : p.map q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((q.comp ι).injective.comp (Subtype.val_injective (p := fun t => t ∈ F))) ?_ ?_
    · intro t
      change (p.map q).eval (q (ι t.val)) = 0
      rw [Polynomial.eval_map_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hM ((Arr.map_eq_bot_iff (by simpa using hu)).mpr
        (kill _ t.property)))
    · exact Polynomial.natDegree_map_le.trans_lt (by simpa using hF)
  apply m.ne_top
  rw [eq_top_iff, ← h, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (p.coeff n) = 0 by
    rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero])

variable [Uncountable K]
include ι

theorem primitive_nonzero
    (reflect : ∀ a, IsUnit (f a) → IsUnit a)
    (p : Polynomial A) (h : Ideal.span (Set.range p.coeff) = ⊤)
    : ∃ t, t ≠ 0 ∧ IsUnit (p.eval (ι t)) := by
  by_contra! g
  exact Set.not_countable_univ (((primitive_countable f ι reflect p h).insert 0).mono
    (fun t _ => or_iff_not_imp_left.mpr (g t)))

theorem units_sub (reflect : ∀ a, IsUnit (f a) → IsUnit a) (a : A)
    : ∃ u v : Aˣ, a = u - (v : A) := by
  let p := Polynomial.X + Polynomial.C a
  obtain ⟨t, ht, h⟩ :=
    primitive_nonzero f ι reflect p
      ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, by simp [p]⟩))
  refine ⟨h.unit, ((isUnit_iff_ne_zero.mpr ht).map ι).unit, ?_⟩
  simp [p]

end ActorRing

namespace ActorRing

open AG

theorem ff
    {C : Sheet} [C.Length] [C.Ranked]
    {W : C.Ob}
    (k : Type) [Field k] [Infinite k]
    {A : Type} [CommRing A] [Algebra k A]
    {K : Type*} [Field K] [Uncountable K]
    (f : A →+* W.End)
    (ι : K →+* A) (reflect : ∀ a, IsUnit (f a) → IsUnit a)
    : (Spec k A).FF := by
  refine Spec.ff_of_primitive k ?_
  intro p h
  obtain ⟨t, -, g⟩ := primitive_nonzero f ι reflect p h
  exact ⟨_, g⟩

end ActorRing
end OAI.NumberTheory.BSD.RADCOM.C11
