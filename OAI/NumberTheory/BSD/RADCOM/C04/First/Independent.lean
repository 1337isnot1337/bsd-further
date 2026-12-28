/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-!
# Independent families in rank lattices
-/

public section
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {ι : Type*} {x : ι → L}

namespace OAI.NumberTheory.HeckeWeil.AR

lemma len_iSup_le [Fintype ι] (x : ι → L) : len (⨆ i, x i) ≤ ∑ i, len (x i) := by
  simpa [Finset.sup_eq_iSup] using len_sum Finset.univ x

lemma saturate_len [Fintype ι] {w : ι → ℝ} (h : ∀ i, len (x i) ≤ w i)
    (hs : ∑ i, w i ≤ len (⨆ i, x i)) :
    iSupIndep x ∧ ∀ i, len (x i) = w i := by
  have he : (∑ i, len (x i)) = ∑ i, w i :=
    (Finset.sum_le_sum fun i _ => h i).antisymm (hs.trans (len_iSup_le _))
  refine ⟨iSupIndep_iff_len.mpr ((len_iSup_le _).antisymm (he.le.trans hs)), ?_⟩
  intro i
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (Finset.mem_univ _)

end OAI.NumberTheory.HeckeWeil.AR

namespace iSupIndep

variable {κ : Type*} {u : ι × κ → L}

lemma prod_right (h : iSupIndep u) (i : ι) : iSupIndep (fun j => u (i,j)) :=
  h.comp (f := fun j => (i,j)) (fun _ _ e => congr_arg Prod.snd e)

lemma prod_left [Finite ι] [Finite κ] (h : iSupIndep u) :
    iSupIndep (fun i => ⨆ j, u (i,j)) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [iSupIndep_iff_len, ← iSup_prod, h.len_iSup, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => (h.prod_right i).len_iSup.symm

end iSupIndep
