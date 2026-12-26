/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Score

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

theorem volume_mod {E : Env} {q} (hq : (master E)⁻¹ ^ 2 ≤ q)
    {G b} (a : Audible G b) : G.Mod ((4 * octaveTotal E q b)⁻¹) := by
  have d := octaveTotal_lower E hq b
  rcases a with rfl | ⟨rfl,h⟩ <;> trop

variable {E : Env}

open Classical

@[legal_def 1] def dual (u : Rod E) : Score E :=
  Score.atom (probeNote u (std false)) + Score.atom (probeNote u (std true))

@[legal_def 1] def partChord (u : Rod E) (q : ℝˢ) (i : Rung E) : Score E :=
  Score.pedal (fun b => if EmitAt E q b (hval i) then 1 else 0)
    (dual ((octave E (hval i)) • u)) (by legal)
    (fun _ => by split <;> trop)

/-- Probe pair with octave emission prefix.
At band zero for literal rates: sum of the two probe notes scaled by 1/(4q). -/
@[legal_def 1] def chord (u : Rod E) (q : ℝˢ) (hq : (master E)⁻¹ ^ 2 ≤ q) : Score E :=
  Score.pedal (fun b => (4 * octaveTotal E q b)⁻¹)
    (Score.sum (partChord u q)) (by legal) (volume_mod hq)

open Stencil

variable (E : Env)

/-- Score of a stencil: probe along its frequency readout,
charged at the specified resolution (clamped from below outside
the intended domain). -/
@[legal_def 1] def stem (r : Row) (t : ℝˢ) (s : Stencil) : Score E :=
  chord (rod E r s)
    (max (rate s E r t) ((master E)⁻¹ ^ 2)) (le_max_right ..)

theorem stem_eq (r) {t} (ht : |t| ≤ clockCap) {s} (hs : Sized s) :
    stem E r t s = chord (rod E r s) (rate s E r t) (rate_bounds hs E r ht).1 := by
  unfold stem
  congr 1
  exact max_eq_left (rate_bounds hs E r ht).1

/-- Sum over the raw grid axes. -/
@[legal_def 1] def bank (r : Row) (t : ℝˢ) :=
  Score.sum (fun i => stem E r t (axis i))

/-- Trace rate, normalized by marker count. -/
@[legal_def 1] def j (r : Row) (t : ℝˢ) :=
  Score.scale m⁻¹ (
    Score.scale hedge (bank E r t) +
    Score.sum (fun i => stem E r t (extra i)))

/-- Physical direction. -/
@[legal_def 1] def axial (r : Row) (t : ℝˢ) (x : Vec) :=
  stem E r t (physical x)

/-- Tilt penalty. -/
@[legal_def 1] def pen (r : Row) :=
  Score.scale (Q 1100) (Score.sum (fun i : Col =>
    Score.sum (fun l : Check => Score.atom (tiltNote (peg E r i) l))))

/-- Ignition rate. -/
@[legal_def 1] def ign (r : Row) (t : ℝˢ) :=
  j E r t + pen E r

/-- Flash pulse rate, before scaling by pulse time. -/
@[legal_def 1] def flash (r : Row) (t : ℝˢ) (k : Marker) :=
  axial E r t (hsingle (markCol k) 1) + Score.scale hedge (j E r t) + pen E r

/-- Ignition proxy rate (axis-only). -/
def proxy (r : Row) (t : ℝˢ) :=
  Score.scale (Q 900) (bank E r t) + pen E r

end OAI.NumberTheory.RankCircuits.Harp
