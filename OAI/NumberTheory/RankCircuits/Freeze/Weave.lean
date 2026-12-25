/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Freeze.Reel
public import OAI.NumberTheory.RankCircuits.Freeze.Render

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys

open EC Spectral Matrix

variable {E : Env}

variable (J : Job E)

def threadTone : Bichar (Pad J) J.K := J.bow.pi _

theorem thread_perfect : (threadTone J).Perfect := J.bow_perfect.pi _

abbrev Web := Fin 2 → Pad J

def webTone : Bichar (Web J) J.K := (threadTone J).pi _

theorem web_perfect : (webTone J).Perfect := (thread_perfect J).pi _

theorem webTone_eq (x z : Web J)
    : webTone J x z = threadTone J (x 0) (z 0) * threadTone J (x 1) (z 1) := by
  rw [webTone, Bichar.pi_apply, Fin.prod_univ_two]

namespace Reel

variable {J} {L : Type*} (R : Reel J L)

def hAct : Shift (Pad J) L Unit where
  go x := R.hor x
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [hor_add]; rfl
  inv _ _ := rfl

def vAct : Shift (Pad J) L Unit where
  go x := R.ver x
  color _ := ()
  zero := by simp
  add _ _ _ := by rw [ver_add]; rfl
  inv _ _ := rfl

def ago (z : Web J) : Equiv.Perm L := R.ver (z 1) * R.hor (z 0)

def weave : Shift (Web J) L Unit where
  go z := R.ago z
  color _ := ()
  zero := by simp [ago]
  add x y i := by
    rw [ago, Pi.add_apply, Pi.add_apply, ver_add, hor_add, mul_assoc, (R.ver_hor ..).left_comm]
    rfl
  inv _ _ := rfl

def woven (u : Web J → J.K) := render (webTone J) R.weave u
def horizontal (u : Pad J → J.K) := render (threadTone J) R.hAct u
def vertical (u : Pad J → J.K) := render (threadTone J) R.vAct u

theorem woven_mul [Fintype L] (u v : Web J → J.K) : R.woven (u * v) = R.woven u * R.woven v :=
  render_mul (web_perfect J) u v

theorem horizontal_mul [Fintype L] (u v : Pad J → J.K)
    : R.horizontal (u * v) = R.horizontal u * R.horizontal v :=
  render_mul (thread_perfect J) u v

theorem woven_h (u : Pad J → J.K) : R.woven (fun x => u (x 0)) = R.horizontal u :=
  render_restrict (web_perfect J) (thread_perfect J)
    (fun x => x 0)
    (fun z => ![z,0])
    (by simp [webTone_eq]) (by simp [weave, ago, hAct]) u

theorem woven_v (u : Pad J → J.K) : R.woven (fun x => u (x 1)) = R.vertical u :=
  render_restrict (web_perfect J) (thread_perfect J)
    (fun x => x 1)
    (fun z => ![0,z])
    (by simp [webTone_eq]) (by simp [weave, ago, vAct]) u

theorem mat_pad (u : Pad J → J.K) : mat R.action (u ∘ pad J) = R.vertical u :=
  render_restrict (tone_perfect J) (thread_perfect J) (A := R.action) (B := R.vAct) (pad J)
    (fun z => join J z 0)
    (by simp [tone_join, threadTone, Bichar.pi_apply]) (by simp [action, raw, vAct]) u

theorem vertical_place [Fintype L] (u : Pad J → J.K) (y : Fin E.r → Z) (σ : J.Gal)
    : R.vertical u * pm J.K (R.place y σ) = pm J.K (R.place y σ) * R.vertical u := by
  refine render_pm (A := R.vAct) (B := R.vAct) (thread_perfect J) (thread_perfect J) (R.place y σ)
    id id
    (fun _ _ => rfl)
    ?_ u
  exact fun z i => DFunLike.congr_fun (R.ver_place y z σ).eq i

/-- The adjoint relation on the grid extends coordinatewise to the pad. -/
theorem threadTone_braid (π : J.Gal) (d : Grid J.d → Grid J.d)
    (h : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z)) (x z : Pad J)
    : threadTone J (d ∘ x) z = threadTone J x (braid J (J.strain π).toAddMonoidHom z) := by
  simp [threadTone, Bichar.pi_apply, h, braid]

/-- The shear adds the scaled adjoint of the vertical coordinate to the horizontal one. -/
theorem horizontal_slope [Fintype L] (u : Pad J → J.K) (π : J.Gal) (j : ℤ)
    (d : Grid J.d → Grid J.d) (h : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z))
    : R.horizontal u * pm J.K (R.slope π j)
      = pm J.K (R.slope π j) * R.woven (fun x => u (x 0 + j • (d ∘ x 1))) := by
  refine render_pm (A := R.weave) (B := R.hAct) (web_perfect J) (thread_perfect J) _
    (fun x => x 0 + j • (d ∘ x 1)) (fun z => ![z, j • braid J (J.strain π).toAddMonoidHom z])
    ?_ ?_ u
  · intro x z
    simp [webTone_eq, Bichar.add_left, Bichar.zsmul_left, Bichar.zsmul_right,
      threadTone_braid π d h]
  · intro z i
    exact DFunLike.congr_fun ((R.hor_pitch z (j • (J.strain π).toAddMonoidHom)).trans
      (mul_assoc ..)) i

/--
For horizontal transport, move around the full corrected placement
(inverse on right).
-/
theorem horizontal_place
    [Fintype L]
    (u : Pad J → J.K) (y : Fin E.r → Z)
    (π : J.Gal) (d : Grid J.d → Grid J.d) (h : ∀ x z, J.bow (d x) z = J.bow x (J.strain π z))
    : R.horizontal u * pm J.K (R.place y π⁻¹)
      = pm J.K (R.place y π⁻¹) * R.horizontal (fun x => u (d ∘ x)) := by
  refine render_pm (A := R.hAct) (B := R.hAct) (thread_perfect J) (thread_perfect J) (R.place y π⁻¹)
    (fun x => d ∘ x) (braid J (J.strain π).toAddMonoidHom) (threadTone_braid π d h) ?_ u
  intro z i
  have e : SemiconjBy (R.place y π) (R.hor z) (R.hor (braid J (J.strain π).toAddMonoidHom z)) := by
    refine SemiconjBy.mul_left (R.spin_hor (J.strain π) z) ?_
    rw [SemiconjBy, ← hor_add, ← hor_add, add_comm]
  rw [place_inv]
  exact DFunLike.congr_fun e.inv_symm_left.eq.symm i

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Keys.Reel
