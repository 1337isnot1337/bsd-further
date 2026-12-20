/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Inflate
public import OAI.NumberTheory.HeckeWeil.EN.MapAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProveImage

/-!
# Assembly of MapAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale} {A B : Reg s}

lemma proveOnto (G : Geo s) (p : Value A B) [EA G] : OntoResults G p where
  len_inflate_zero h := ENProof.len_inflate_zero h

lemma proveMonoMap (G : Geo s) (i : Value A B) [EA G] : MonoMapResults G i where
  pull_eq_restrict h := ENProof.pull_eq_restrict h
  restrict_anchor h := ENProof.restrict_anchor h

/-- MapAPI, including ImageAPI. -/
theorem mapAPI : MapAPI where
  toImageAPI := imageAPI
  onto G _ _ p _ _ := proveOnto G p
  monoMap G _ _ i _ _ := proveMonoMap G i

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
