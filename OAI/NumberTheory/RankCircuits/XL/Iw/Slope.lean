/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Drum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : Fin 3 → End ℤ_[p] H}
  {l l' : List (Option ι)} {f g : End ℤ_[p] H} {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

def cylinder (D : Fin 3 → End ℤ_[p] H) (k : ℕ) : End ℤ_[p] H :=
  drum (ink D) (stud 0 k) (stud 1 k) (stud 2 k)

lemma cylinder_from (D : Fin 3 → End ℤ_[p] H) (k : ℕ) (i : Fin 3) :
    ∃ j l, cylinder D k = drum (ink D) (stud i k) (stud j k) (stud l k) := by
  unfold cylinder
  fin_cases i
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,0,drum_cycle ..⟩
  · exact ⟨0,1,(drum_cycle ..).symm⟩

/-- A p-free symbol of degree at least 12k contains 4k copies of one of the three letters. -/
lemma long_block (a : Multiset (Option (Fin 3))) (k : ℕ) (hn : none ∉ a)
    (ha : 12 * k ≤ a.card) : ∃ i, stud i (4 * k) ≤ a := by
  rw [← Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _), Fintype.sum_option,
    Multiset.count_eq_zero.mpr hn, zero_add] at ha
  have bound : ∑ _i : Fin 3, 4 * k ≤ ∑ i, a.count (some i) := by
    simpa [← mul_assoc] using ha
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty bound
  exact ⟨i, Multiset.le_count_iff_replicate_le.mp hi⟩

variable {k t : ℕ}

lemma Thin.lift (h : Thin D E t) (hk : 0 < k) (lock : Locked D E k)
    (holds : Holds D M) (sub : ∀ x ∈ M, p.val • x = 0 → x ∈ E)
    (xm : x ∈ M) (cx : Cool D d (p.val • x)) (z : cylinder D k x = 0) :
    Cool D (d + 12 * k) x := by
  apply h.grade.descend (h.depth x)
  intro a ha hx
  by_cases hn : none ∈ a
  · obtain ⟨b, rfl⟩ := peel_mem hn
    rw [Multiset.card_add, Multiset.card_singleton] at ha hx
    rw [h.grade.peel_p hx b le_rfl]
    exact cx.blank b (by omega)
  obtain ⟨i, hi⟩ := long_block a k hn (by omega)
  obtain ⟨r, rfl⟩ := exists_add_of_le hi
  rw [Multiset.card_add, stud_card] at ha hx
  obtain ⟨j, l, e⟩ := cylinder_from D k i
  rw [e] at z
  refine drum_vanish i j l h.grade lock hx (fun u => sub _ (holds.tint xm _) ?_) z
  rw [← map_nsmul]
  apply cx.blank
  rw [Multiset.card_add, stud_card]
  omega

lemma Thin.roll (h : Thin D E t) : ∃ b C, Roller D E b C := by
  obtain ⟨k, hk, lock⟩ := h.lock
  refine ⟨cylinder D k, 12 * k, rolls_drum D hk 0 1 2, ?_, ?_⟩
  · apply (h.finite (0 + 12 * k)).subset
    rintro x ⟨xe, z⟩
    exact ⟨xe, h.lift hk lock h.holds (fun _ h _ => h) xe (cool_zero_iff.mpr (h.tor x xe)) z⟩
  · intro F holds sub m
    induction m with
    | zero =>
      intro x _ hx _
      rw [pow_zero, one_smul] at hx
      rw [hx]
      exact cool_zero _ _
    | succ m ih =>
      intro x xm hx z
      rw [Nat.mul_succ]
      refine h.lift hk lock holds sub xm (ih _ (F.nsmul_mem xm _) ?_ ?_) z
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, z, smul_zero]

end OAI.NumberTheory.RankCircuits.XL.Iw
