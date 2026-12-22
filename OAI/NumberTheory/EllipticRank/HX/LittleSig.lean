/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.HX.LittleOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Little
open Scale

abbrev knobs (G : Scale) : Knobs where
  Wire := Wire G
  Arr := Arr
  ar := G.Small
  prodCore := prod
  idCore := id
  compCore := MatZ.comp
  pairCore := pair
  fstCore := fst
  sndCore := snd
  piCore := pi
  tupleCore := tuple
  evalCore := eval
  singleCore := single
  subtotalCore := subtotal

local instance {I : NSA.Obj.{0}} [(knobs G).Ar I] : G.Small I :=
  Knobs.Ar.size (K := knobs G)

instance : (knobs G).Coherent where
  fst_pair f g := fst_pair f g
  snd_pair f g := snd_pair f g
  sum_id A B := sum_id A B
  eval_tuple h k := eval_tuple h k
  subtotal_empty := subtotal_empty
  subtotal_plus A _ _ h := subtotal_plus A h
  eval_single_self h := eval_single_self h _
  eval_single_of_ne h hw := eval_single_ne hw h
  codiag_single A i := codiag_single A i
  comp_codiag f := comp_codiag f

/-- HX signature with Little wires: indices as wires and integer matrices as arrows. -/
abbrev sig (G : Scale) : Sig G where
  toKnobs := knobs G
  arity := ⟨by assumption⟩

end Little
end OAI.NumberTheory.RankCircuits.HX
