/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.AR.Gap

namespace OAI.NumberTheory.BSD.RADCOM.Compare
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [ValLat L] [IsModularLattice L]
variable {d p q w x x' y y' : L}

private lemma one_slip (h : x ≤ (d ⊓ y) ⊔ p) :
    gap (d ⊓ (x ⊔ p)) (y ⊔ q) ≤ gap (d ⊓ p) q := by
  refine (gap_mono_left (y := y ⊔ (d ⊓ p)) ?_ _).trans (gap_sup_left_le ..)
  calc
    d ⊓ (x ⊔ p) ≤ d ⊓ (p ⊔ (d ⊓ y)) :=
      inf_le_inf_left _ <| sup_le (sup_comm _ p ▸ h) le_sup_left
    _ = d ⊓ p ⊔ (d ⊓ y) := (inf_sup_assoc_of_le _ inf_le_left).symm
    _ ≤ _ := sup_le le_sup_right (inf_le_right.trans le_sup_left)

/-- Error in replacing a vertical factor by a surrogate.
`x`, `x'` are grids with vertical packets; `y`, `y'` corresponding
grids with surrogate packets. `p`, `q` are sums of twenty auxiliary
packets; `d` is the cone used for transfer.

Choose representatives *in the first grid* modulo `p`. This costs nothing,
so only the second grid and the return trip contribute to the error. -/
public theorem slip
    (h : x ≤ (d ⊓ y) ⊔ p)
    (h' : x' ≤ (d ⊓ y') ⊔ p)
    (hw : (y ⊔ q) ⊓ (y' ⊔ q) ≤ w ⊔ q)
    (hspan : w ≤ (d ⊓ w) ⊔ q) :
    gap ((x ⊓ x') ⊔ p) (w ⊔ p) ≤
      gap (d ⊓ p) q + gap (d ⊓ q) p := by
  let u := ((x ⊓ x') ⊔ p) ⊓ (d ⊓ y)
  have hu : u ⊔ p = (x ⊓ x') ⊔ p := by
    unfold u
    rw [inf_sup_assoc_of_le _ le_sup_right]
    exact inf_eq_left.mpr (sup_le (inf_le_left.trans h) le_sup_right)
  have low : u ≤ d ⊓ y := inf_le_right
  have high : u ≤ d ⊓ (x' ⊔ p) :=
    le_inf (low.trans inf_le_left) (inf_le_left.trans (sup_le_sup_right inf_le_right _))
  have lift : u ⊓ (y' ⊔ q) ≤ d ⊓ (w ⊔ q) :=
    le_inf (inf_le_left.trans (low.trans inf_le_left))
      ((inf_le_inf_right _ (low.trans (inf_le_right.trans le_sup_left))).trans hw)
  have bound := gap_triangle u (u ⊓ (y' ⊔ q)) (w ⊔ p)
  rw [gap_inf] at bound
  have total := (gap_sup_right_le _ _ p).trans <| bound.trans <| add_le_add
    ((gap_mono_left high _).trans (one_slip h'))
    ((gap_mono_left lift _).trans (one_slip hspan))
  rwa [hu, sup_assoc, sup_idem] at total

end OAI.NumberTheory.BSD.RADCOM.Compare
