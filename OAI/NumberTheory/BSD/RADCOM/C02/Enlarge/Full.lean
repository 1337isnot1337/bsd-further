/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Copies

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G

/-- All label permutations allowed as gates. -/
class Full (F : Frame) : Prop where
  realize (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω) :
    ∃ g : A ⟶ᵍ B, ∀ ω, F.eval g ω = f ω

/-- Realize a given row permutation. -/
def realize {F : Frame} [Full F] (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω) :
    A ⟶ᵍ B :=
  (Full.realize A B f).choose

lemma eval_realize {F : Frame} [Full F] (A B : F) (f : ∀ ω, F.L A ω ≃ F.L B ω)
    (ω) : F.eval (realize A B f) ω = f ω :=
  (Full.realize A B f).choose_spec ω

/-- A copy register with one slot represents the unit register. -/
def singletonUnit (F : Frame) [Copies F] [Full F] (I : Slots) [Subsingleton I] :
    F.copy I ⟶ᵍ F.unit :=
  realize _ _ fun ω =>
    (F.write I ω).symm.trans
      (equivOfSubsingletonOfSubsingleton (fun _ => F.dot ω) (fun _ => Classical.choice I.ne))

end OAI.NumberTheory.BSD.RADCOM.Enlarge
