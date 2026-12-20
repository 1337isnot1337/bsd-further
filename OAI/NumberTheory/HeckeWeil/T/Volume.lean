/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Convex
public import OAI.NumberTheory.HeckeWeil.T.Volume.Sum
public import OAI.NumberTheory.HeckeWeil.T.Volume.Determinant

/-!
# Volume rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open scoped Classical

instance : VolAPI where
  rules := {
    vol_limit L r _ hg := L.net_lim r hg
    vol_le_hub L r _ hg := L.net_ge r hg
    vol_subsingleton L r := L.v_one r
    vol_wire L r := L.v_wire r
    vol_iso L r := L.v_iso r
    vol_rows L r _ _ g := L.v_rows r g
    total_left L r _ _ _ hg _ h := L.t_left r hg h
    vol_shift L r := L.v_shift r
    vol_prod L r _ _ _ _ _ hg hh := L.v_product r hg hh
    vol_face L r := L.v_face r
    vol_gets L _ _ _ _ _ p := L.v_get p
    vol_transl L h r := L.v_transl r h
    vol_convex L r := L.v_convex r
    vol_joint L h r _ _ _ _ hv := L.v_joint r h hv }
  total_sum L r _ _ _ _ _ hg _ ig := L.t_sum_full r hg ig

end OAI.NumberTheory.HeckeWeil.T
