/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.HX.LittleOps

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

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
  subtotalCore := subtotal

local instance {I : NSA.Obj.{0}} [(knobs G).Ar I] : G.Small I :=
  Knobs.Ar.size (K := knobs G)

instance : (knobs G).Coherent where
  legal_zero := show Legal (fun A B : Wire G => (0 : Arr A B)) by legal
  legal_hadd := show Legal (fun A B : Wire G => fun f g : Arr A B => f+g) by legal
  legal_neg := show Legal (fun A B : Wire G => fun f : Arr A B => -f) by legal
  legal_hsub := show Legal (fun A B : Wire G => fun f g : Arr A B => f-g) by legal
  legal_comp := show Legal (fun A B D : Wire G =>
      fun (g : Arr B D) (f : Arr A B) => g.comp f) by legal
  legal_prod := legal_prod
  legal_id := legal_id
  legal_pair := legal_pair
  legal_fst := legal_fst
  legal_snd := legal_snd
  legal_pi := show Legal (fun I [(knobs G).Ar I] => @pi G I) by legal
  legal_eval := show Legal (fun I [(knobs G).Ar I] => @eval G I) by legal
  legal_subtotal := show Legal (fun I [(knobs G).Ar I] => @subtotal G I) by legal
  legal_tuple := show Legal (fun A I [(knobs G).Ar I] => @tuple G I A) by legal
  fst_pair f g := fst_pair f g
  snd_pair f g := snd_pair f g
  sum_id A B := sum_id A B
  eval_tuple h k := eval_tuple h k
  subtotal_empty := subtotal_empty
  subtotal_plus A _ _ h := subtotal_plus A h

/-- HX signature with Little wires: indices as wires and integer matrices as arrows. -/
abbrev sig (G : Scale) : Sig G where
  toKnobs := knobs G
  arity := ⟨by assumption⟩

end Little
end OAI.NumberTheory.RankCircuits.HX
