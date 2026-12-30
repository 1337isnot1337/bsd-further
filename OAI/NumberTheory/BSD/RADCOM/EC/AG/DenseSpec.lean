/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Spec
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.PointClosed
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-!
# Density criterion on an affine
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Spec

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/--
If tests landing in a pointwise closed subfunctor jointly detect all
scalars, all points belong to the subfunctor.
-/
theorem of_scalar
    {Z : (Spec A B).Sub}
    (h : Z.PointClosed) (hs : ∀ b : B, (∀ R (x : Spec A B R), Z x → x b = 0) → b = 0)
    {S} (x : Spec A B S)
    : Z x := by
  let p := (IsLocalRing.maximalIdeal S).comap x
  obtain ⟨g, e⟩ := exists_germ p x (fun d => IsLocalRing.notMem_maximalIdeal.mp d.property)
  suffices hz : Z (germ A p) by
    rw [← e]
    exact Z.map_mem _ fun _ => hz
  refine h.detect _ ?_
  intro r hr
  obtain ⟨⟨b, d⟩, e⟩ := IsLocalization.surj p.primeCompl (S := Localization.AtPrime p) r
  change r * germ A p d = germ A p b at e
  suffices hz : germ A p b = 0 from
    (show IsUnit (germ A p d) from IsLocalization.map_units (Localization.AtPrime p) d)
      |>.mul_left_eq_zero.mp (e.trans hz)
  apply (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) b).mpr
  -- On Z, the numerator vanishes wherever the denominators are units.
  -- Clear one denominator uniformly, then use scalar detection on B.
  let u := Z.ι.comap.comp (coord A B)
  obtain ⟨w, hw⟩ := Space.Fn.exists_mul_eq_zero (u.toMonoidHom.comp p.primeCompl.subtype)
    (u b) (by
      intro T t hu
      let y := Z.space.map t.grid t.x
      obtain ⟨l, hl⟩ := exists_germ p y.val hu
      have hz : Z ((Spec A B).mapOne l (germ A p)) := by
        rw [hl]
        exact y.property
      change y.val b = 0
      rw [← hl]
      change l (germ A p b) = 0
      rw [← e, map_mul, hr T l hz, zero_mul])
  refine ⟨w, hs _ fun R y hy => ?_⟩
  rw [map_mul]
  exact congrArg (Space.Fn.eval (X := Z.space) ⟨y, hy⟩) hw

end OAI.NumberTheory.BSD.RADCOM.AG.Spec
