/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Gems.Shape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems
open scoped Classical
variable {g : Grid} {a b : Shape g} (f : a.Hom b)

def basis (a : Shape g) (x : a.slot) : a.Sig := a.coord.symm fun z => if x = z then 1 else 0

def cf (z : b.slot) (x : a.slot) := b.coord (f (basis a x)) z

abbrev Fiber (a : Shape g) (c : g.C) := {x : a.slot // a.cell x = c}

/-- The indicator of a cell retains exactly the basis terms in its fiber. -/
lemma fiber_expand (s : a.Sig) (c : g.C) :
    (Pi.single c 1 : g.𝕜) • s = ∑ᶠ x : Fiber a c, (a.coord s x).val • basis a x := by
  let := Fintype.ofFinite a.slot
  let slots := Finset.univ.filter (fun x => a.cell x = c)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype (p := fun x => a.cell x = c)
    slots (by simp [slots]) (fun x => (a.coord s x).val • basis a x)]
  apply Shape.sig_ext
  intro y
  rw [a.coord_smul]
  simp only [map_sum, Finset.sum_apply, map_nsmul, Pi.smul_apply]
  simp [basis, slots, nsmul_eq_mul, Pi.single_apply, ite_smul]

lemma cf_fiber (s : a.Sig) (z) :
    b.coord (f s) z = ∑ᶠ x : Fiber a (b.cell z), cf f z x * a.coord s x := by
  -- Linearity lets us project before applying f without changing coordinate z.
  have keep : b.coord (f ((Pi.single (b.cell z) 1 : g.𝕜) • s)) z = b.coord (f s) z := by
    rw [map_smul, b.coord_smul, Pi.single_eq_same, one_smul]
  let := Fintype.ofFinite (Fiber a (b.cell z))
  rw [← keep, fiber_expand, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp only [map_sum, Finset.sum_apply, map_nsmul, Pi.smul_apply]
  simp [cf, nsmul_eq_mul, mul_comm]
