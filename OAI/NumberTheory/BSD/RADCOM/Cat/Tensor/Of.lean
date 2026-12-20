/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Route

/-!
# The canonical Weave is good
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset

variable {C : Sheet} [C.Tensor] {ι : Type*}
variable {s t : Finset ι}

theorem nodup_of_mul (h : Disjoint s t) : (s.toList ++ t.toList).Nodup :=
  List.nodup_append'.mpr ⟨nodup_toList _, nodup_toList _, fun _ hx hy =>
    disjoint_left.mp h (mem_toList.mp hx) (mem_toList.mp hy)⟩

theorem perm_of_mul [DecidableEq ι] (h : Disjoint s t) :
    (s.toList ++ t.toList).Perm (s ∪ t).toList :=
  (List.perm_ext_iff_of_nodup (nodup_of_mul h) (nodup_toList _)).mpr (by simp)

variable (X : ι → C.Ob)

theorem route_of_mul [DecidableEq ι] (h : Disjoint s t) :
    Route X (s.toList ++ t.toList) (s ∪ t).toList ((of X).mul s t) := by
  rw [of_mul]
  exact route_weave _ (perm_of_mul h) (nodup_of_mul h)

@[wt] theorem of_good : (of X).Good where
  unit_on := by wt
  mul_on _ _ := by rw [of_mul]; wt
  unit_iso := by rw [of_unit]; wt
  mul_iso h := by
    classical
    exact (route_of_mul X h).iso
  comm {s t} h := by
    classical
    have r := (route_of_mul X h.symm).comp (.swap _ _)
    rw [union_comm] at r
    exact r.unique (route_of_mul X h) (nodup_of_mul h)
  unit_mul s := by
    classical
    rwₒ [of_unit, one_mul, of_mul, empty_union, toList_empty, List.nil_append,
      weave_self _ (nodup_toList _), comp_id]
    rfl
  assoc {_} {s t u} hst hsu htu := by
    have r := (route_of_mul X (disjoint_union_left.mpr ⟨hsu,htu⟩)).comp
      ((route_of_mul X hst).mul (.id _))
    have q := (route_of_mul X (disjoint_union_right.mpr ⟨hst,hsu⟩)).comp
      ((Route.id _).mul (route_of_mul X htu))
    rw [List.append_assoc, union_assoc] at r
    exact r.unique q (r.perm.symm.nodup (nodup_toList _))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
