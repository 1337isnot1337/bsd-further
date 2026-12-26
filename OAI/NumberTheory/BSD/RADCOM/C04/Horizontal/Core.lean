/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Unary
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open LitMult Sheet Filter

section
variable (W : Coh) [W.Coords] (E : Curve) (p : Nat.Primes) (h : ℝ)

def actAt (A B : HMat ℕ) (m : LitMult E) : W.C.Arr :=
  (W.place p).shadow h (W.horiz E A) (W.horiz E B) (W.act E A B m)

lemma actAt_on (A B m) :
    W.actAt E p h A B m :ₒ
      (W.place p).red h (W.horiz E A) ⟶ (W.place p).red h (W.horiz E B) :=
  (W.place p).shadow_on ..

@[simp, wt] lemma src_actAt (A B m) :
    (W.actAt E p h A B m).src = (W.place p).red h (W.horiz E A) := (W.actAt_on ..).src

@[simp, wt] lemma tgt_actAt (A B m) :
    (W.actAt E p h A B m).tgt = (W.place p).red h (W.horiz E B) := (W.actAt_on ..).tgt
end

end OAI.NumberTheory.BSD.RADCOM.Coh
