/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Literal multiplier API

Admissibility of high powers, substitutions, deck translations, walls and coordinates,
from the bounds in `LitMult.Proof`. Those use powers of fixed sections scaled to norm ≤ 1
at all finite places; cost is arch log budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter CategoryTheory AG Space

section
variable {E : Curve} {A : HMat ℕ} {m : LitMult E}
variable {P : QMat ℕ ℕ} {t : pt KB ⟶ E.world}

lemma Adm.pull (hm : Adm A m) (hP : P.Integral True color color) :
    Adm (A.pull P) (LitMult.pull A P m) :=
  hm.imp fun _ h => h.pull hP

lemma Adm.deck (hm : Adm A m) (ht : IsOfFinAddOrder t) :
    Adm A (LitMult.deck A t m) :=
  hm.imp fun _ h => h.deck ht

lemma adm_wall (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • v.sq) (wall E a v P r) :=
  (good_wall _ hv hP hr).adm

end

namespace Coord

variable (d : Coord) (E : Curve) {i : ℕ} {r s : ℚ}

lemma standard_baseWidth (i) : (d.baseWidth i).Standard True color := by
  rw [baseWidth, QMat.sq_unitRow]
  exact (HMat.Standard.diagId _).nsmul _

lemma ell_add (i a) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    d.ell E i a (r+s) =ᶠ[divFilter] d.ell E i a r * d.ell E i a s :=
  bake_add_exp hr hs _

lemma width_add (i r s) : d.width i (r+s) = d.width i r + d.width i s := by
  simp [width_eq, add_smul]

lemma nice_pencil (hi : color i = .E) (b) :
    (E.wLine (d.baseWidth i)).Nice (d.pencil E i b) (pencilCost E) := by
  rw [←labelCost_basic E b]
  exact d.nice_form E _ hi

lemma good_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Good (d.width i r) (d.ell E i a r) (r * labelCost E a) := by
  rw [width_eq]
  exact good_bake (d.standard_baseWidth i) (d.nice_form E a hi) hr

lemma adm_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Adm (d.width i r) (d.ell E i a r) :=
  (d.good_ell E hi a hr).adm

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult
