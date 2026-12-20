/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.Gets.Sum

/-!
# Comparison API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open Gen

instance : GetsAPI where
  getsRules := {
    refl := Gets.k_refl
    mono := Gets.k_mono
    weaken p _ h := Gets.k_weaken p h
    trans := Gets.k_trans
    shift := Gets.k_shift
    prod p _ _ _ _ _ q := Gets.k_prod p q
    rows p _ _ f := Gets.k_rows p f
    left p _ _ _ A := Gets.k_left p A
    piece hg hh _ x y a _ e c g h b := Gets.k_piece hg hh x y a e c g h b
    iso hg _ he := Gets.k_iso hg he
    scale hg a _ hc := Gets.k_scale hg a hc
    zero := Gets.k_zero
    face hg _ hw hn _ ht := Gets.k_face hg hw hn ht
    fork hh _ p _ ht := Gets.k_double _ (Gets.k_fork hh p ht)
    of_branch p i _ ht := Gets.k_of_branch p i ht
    of_sum hg hh _ _ T e _ p := Gets.k_double _ (Gets.k_sum hg hh T e p)
    hub := Gets.k_hub }

end OAI.NumberTheory.HeckeWeil.T
