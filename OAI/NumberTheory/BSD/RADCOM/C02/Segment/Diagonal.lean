/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Literal
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Passive

/-!
# Diagonal literal ray

A shear that adds one row to another allows boosting the primary
block by a positive scalar shift of the auxiliary. Choosing an auxiliary
that starts below the primary block makes the shear fix the base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Hall

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.BSD.RADCOM.C02

open SlotsLA
open scoped Classical

variable {H : Hall} {i k : Slots}

private abbrev replace (b : k) (x : k → H.Pt i) (e : H.Pt i) := fun c => if c = b then e else x c

private def twisted (a b : k) (x : k → H.Pt i) := H.act k (tweak k a b) (H.pack k i x)

private lemma Face.replace (b : k) {x : k → H.Pt i} {e : H.Pt i} {B : k → H.Shapes i}
    {D : H.Shapes i} (hx : ∀ c, H.Face (x c) (B c)) (he : H.Face e D) (c) :
    H.Face (replace b x e c) (fun n => if c = b then D n else B c n) := by
  by_cases h : c = b
  · simpa [Hall.replace, h] using he
  simpa [Hall.replace, h] using hx c

private lemma twisted_join (a b : k) (x : k → H.Pt i) :
    twisted a b x ⊔ H.pack k i x = H.pack k i (replace a x (x a ⊔ x b)) :=
  let hx c := H.faces (x c)
  (((Face.pack _ _ hx).mix_map (extendGL k i (tweak k a b))).sup (Face.pack _ _ hx)).eq
    (Face.pack _ _ (Face.replace a hx ((hx a).sup (hx b)))) (fun _ => tweak_join ..)

/-- The auxiliary row starts below the primary row, so adding it into the
primary row does not change the base. -/
private lemma twisted_fix (a b : k) (x : k → H.Pt i) (le : x b ≤ x a) :
    twisted a b x = H.pack k i x := by
  refine eq_of_len_eq ?_ ((H.actRow k (tweak k a b)).len_eq _)
  rw [← sup_eq_right, twisted_join, sup_eq_left.mpr le]
  congr 1
  funext c
  by_cases hc : c = a <;> simp [replace, hc]

/-- Increase the auxiliary row at speed s, then shear it into the primary row. -/
@[no_expose]
def diagonal (a b : k) (x : k → H.Pt i) (s t : ℝ) :=
  twisted a b (replace b x (shift (x b) (t * s)))

lemma diagonal_literal (a b : k) (x : k → H.Pt i) (s : ℝ) :
    H.Literal _ (diagonal a b x s) := by
  have hh (t : ℝ) :
      replace b x (shift (x b) (t * s)) = fun c => shift (x c) (t * (if c = b then s else 0)) := by
    funext c
    by_cases hc : c = b <;> simp [replace, hc]
  unfold diagonal
  simp_rw [twisted, hh]
  exact (literal_stack k i x (fun c => if c = b then s else 0)).mix _

lemma diagonal_bounds (a b : k) (x : k → H.Pt i) (le : x b ≤ x a)
    {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    H.pack k i x ≤ diagonal a b x s t ∧
      diagonal a b x s t ≤ shift (H.pack k i x) (t * s) := by
  rw [← twisted_fix a b x le, diagonal, twisted, twisted, ← (H.actRow _ _).shift_eq]
  have pos := mul_nonneg ht hs
  constructor
  · apply (H.actRow _ _).mono
    exact H.pack_le _ _ fun c => by
      by_cases hc : c = b
      · simpa [replace, hc] using le_shift (x b) pos
      simp [replace, hc]
  · unfold pack
    rw [← H.stack_shift]
    apply (H.actRow _ _).mono
    exact H.pack_le _ _ fun c => by
      by_cases hc : c = b
      · simp [replace, hc]
      simpa [replace, hc] using le_shift (x c) pos

lemma diagonal_join (a b : k) (x : k → H.Pt i) (s t : ℝ) (y : k → H.Pt i)
    (hxy : ∀ c, x c ≤ y c)
    (hle : shift (x b) (t * s) ≤ y b) :
    diagonal a b x s t ⊔ H.pack k i y =
      H.pack k i (fun c => if c = a then y a ⊔ shift (x b) (t * s) else y c) := by
  let z := replace b x (shift (x b) (t * s))
  have le (c) : z c ≤ y c := by
    by_cases e : c = b
    · simpa [z, replace, e] using hle
    · simpa [z, replace, e] using hxy c
  change twisted a b z ⊔ _ = _
  nth_rw 1 [← sup_eq_right.mpr (H.pack_le _ _ le)]
  rw [← sup_assoc, twisted_join, ← pack_sup]
  congr 1
  funext c
  by_cases e : c = a
  · subst c
    rw [replace, ite_eq_left rfl, ite_eq_left rfl, sup_comm (z a), sup_assoc, sup_eq_right.mpr (le _), sup_comm]
    simp [z, replace]
  · rw [replace, ite_eq_right e, ite_eq_right e, sup_eq_right.mpr (le _)]

end OAI.NumberTheory.BSD.RADCOM.Sep.Hall
