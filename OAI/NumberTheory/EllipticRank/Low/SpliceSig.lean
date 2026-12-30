/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.SpliceArr

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

abbrev Reel.knobs (r : Reel) : Knobs where
  Wire := Cable r
  Arr := Cable.Link
  ar := r.L.Small
  prodCore := Cable.prod
  idCore := Cable.id
  compCore := Cable.comp
  pairCore := Cable.pair
  fstCore := Cable.fst
  sndCore := Cable.snd
  piCore := Cable.pi
  tupleCore := Cable.tuple
  evalCore := Cable.eval
  subtotalCore := Cable.subtotal

namespace Cable
variable {r : Reel} {a b c : r.knobs.Wire} {I : NSA.Obj.{0}}

/-- Underlying upstairs wire of the cable. -/
abbrev core : r.knobs.Wire → r.K.Wire := w

/-- Underlying arrow. -/
abbrev up : r.knobs.Arr a b → r.K.Arr (core a) (core b) := baseMap

@[legal] theorem legal_core : Legal (@core r) := legal_w
@[legal] theorem legal_up : Legal (@up r) := legal_base

open Knobs

theorem core_prod : core (Knobs.prod a b) = Knobs.prod (core a) (core b) := rfl

theorem core_pi (A : I → r.knobs.Wire) :
    core (Knobs.pi A) = Knobs.pi (fun i => core (A i)) := rfl

theorem up_id : up (Knobs.id a) = Knobs.id (core a) := rfl

theorem up_comp (g : r.knobs.Arr b c) (f : r.knobs.Arr a b) :
    up (g.comp f) = (up g).comp (up f) := rfl

theorem up_zero : up (0 : r.knobs.Arr a b) = 0 := rfl

theorem up_add (f g : r.knobs.Arr a b) : up (f + g) = up f + up g := rfl

theorem up_neg (f : r.knobs.Arr a b) : up (-f) = -up f := rfl

theorem up_sub (f g : r.knobs.Arr a b) : up (f - g) = up f - up g := rfl

theorem up_pair (f : r.knobs.Arr c a) (g : r.knobs.Arr c b) :
    up (f.pair g) = (up f).pair (up g) := rfl

theorem up_fst : up (Knobs.fst a b) = Knobs.fst (core a) (core b) := rfl
theorem up_snd : up (Knobs.snd a b) = Knobs.snd (core a) (core b) := rfl

section
variable [r.L.Small I] {A : I → r.knobs.Wire}

theorem up_tuple {f : ∀ i, r.knobs.Arr a (A i)} (hA : Legal A) (hf : Legal f) :
    up (Knobs.tuple f) = Knobs.tuple (fun i => up (f i)) := tuple_map hA hf

theorem up_eval (hA : Legal A) (i : I) :
    up (Knobs.eval A i) = Knobs.eval (fun i => core (A i)) i := eval_map hA i

theorem up_subtotal (p : IPred I) :
    up (Knobs.subtotal a p) = Knobs.subtotal (core a) p := subtotal_map p
end

theorem plotUp {P : Probe} {a b : P → r.knobs.Wire} {f : ∀ p, r.knobs.Arr (a p) (b p)}
    (h : Plot (fun p => up (f p))) : Plot f := h

theorem byUp {f g : r.knobs.Arr a b} (e : up f = up g) : f = g := byBase e

private theorem legComp : Legal (@Arr.comp r.knobs) := by
  legal_intro P a ha b hb c hc g hg f hf
  refine plotUp ?_
  dsimp only [up_comp]
  legal

private theorem smallAr [h : r.knobs.Ar I] : r.L.Small I := h.size
attribute [local instance] smallAr

private theorem legEval :
    Legal (fun I [r.knobs.Ar I] => @Knobs.eval r.knobs I) := by
  legal_intro P I hI h _h A hA i hi
  refine plotUp ?_
  simp only [up_eval (hA.legal _)]
  dsimp only [core_pi]
  legal

instance arLow [r.L.Small I] : r.knobs.Ar I := ⟨inferInstance⟩

/-- A family of arrows is legal once its upstairs arrows are. -/
local macro "legal_up" : tactic => `(tactic| (
  refine plotUp ?_
  dsimp only [up_id, up_zero, up_add, up_neg, up_sub, up_pair, up_fst, up_snd, core_prod]
  legal))

instance : r.knobs.Coherent where
  legal_zero := by
    legal_intro P a ha b hb
    legal_up
  legal_hadd := by
    legal_intro P a ha b hb f hf g hg
    legal_up
  legal_neg := by
    legal_intro P a ha b hb f hf
    legal_up
  legal_hsub := by
    legal_intro P a ha b hb f hf g hg
    legal_up
  legal_id := by
    legal_intro P a ha
    legal_up
  legal_pair := by
    legal_intro P a ha b hb c hc f hf g hg
    legal_up
  legal_fst := by
    legal_intro P a ha b hb
    legal_up
  legal_snd := by
    legal_intro P a ha b hb
    legal_up
  legal_comp := legComp
  legal_prod := legal_prod
  legal_eval := legEval
  legal_pi := by
    legal_intro P I hI h _h
    change Plot (fun p => @pi r (I p))
    legal
  legal_tuple := by
    legal_intro P a ha I hI h _h A hA f hf
    refine plotUp ?_
    simp only [up_tuple (hA.legal _) (hf.legal _)]
    dsimp only [core_pi]
    legal

  legal_subtotal := by
    legal_intro P I hI h _h a ha p hp
    refine plotUp ?_
    simp only [up_subtotal]
    dsimp only [core_pi]
    legal

  sum_id a b := byUp (Coherent.sum_id (core a) (core b))
  fst_pair f g := byUp (Coherent.fst_pair (up f) (up g))
  snd_pair f g := byUp (Coherent.snd_pair (up f) (up g))

  subtotal_empty := byUp (by rw [up_subtotal]; exact Coherent.subtotal_empty)
  subtotal_plus a _ _ hi := byUp (by
    rw [up_add, up_subtotal, up_subtotal, up_eval (by legal)]
    exact Coherent.subtotal_plus _ hi)
  eval_tuple hA hf := byUp (by
    rw [up_comp, up_eval hA, up_tuple hA hf]
    exact Coherent.eval_tuple (by legal) (by legal))

end Cable

abbrev Reel.sig (r : Reel) : Sig r.L where
  toKnobs := r.knobs
  arity := inferInstance
