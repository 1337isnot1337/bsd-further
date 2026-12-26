/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Bisq.Dust

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally

variable {z : Archive}

/-- Pinned integer-grid flags. -/
abbrev Pebble (z : Archive) [z.Paver] :=
  {x : Dust z // ∀ t, z.Pinned (x.val.cut t)}

/-- Array of pebbles, the input for paving and playback. -/
abbrev Pile (z : Archive) [z.Paver] :=
  {x : Span z.E → Pebble z // Legal x}

namespace Pile

variable [z.Paver]

section
variable (x y : Pile z)

/-- Input family. -/
@[legal_def 2] def grain (i : Span z.E) : Dust z := (x.val i).val

theorem rows (t) : z.Pavable (fun i => (x.grain i).val.cut t) :=
  ⟨by legal, fun i => (x.val i).property t⟩

@[legal_def 2] def cross (t : ℝˢ) := z.pave _ (x.rows t)

end

variable [z.Ukulele] [z.PaverOK] (x y : Pile z)

theorem leak (t u) : (x.cross t).leak (y.cross u) = ravg fun i =>
    ((x.grain i).val.cut t).leak ((y.grain i).val.cut u) :=
  PaverOK.pave_leak ..

theorem mono {t u} (h : ∀ i, (x.grain i).val.cut t ≤ (y.grain i).val.cut u) :
    x.cross t ≤ y.cross u := by
  rw [← Sub.leak_eq_zero,leak]
  simp_rw [fun i => Sub.leak_eq_zero.mpr (h i)]
  rw [ravg_const]

theorem flat {t} {u} (h : ∀ i, (x.grain i).val.cut t = u) :
    x.cross t = u := by
  have a (f) (e : f = fun _ => u) (p : z.Pavable f) : z.pave f p = u := by
    subst f; exact PaverOK.pave_const ..
  exact a _ (funext h) _

theorem agrees (t) : x.cross (hceil t) = x.cross t :=
  le_antisymm (x.mono x (fun i => ((x.grain i).box.integral t).le))
    (x.mono x (fun i => ((x.grain i).box.integral t).ge))

theorem cuts : Flag.StepCuts (fun n => x.cross n) (-jumbo) jumbo where
  anti := fun _ _ h => x.mono x (fun i => Flag.antitone _ (by exact_mod_cast h))
  full := x.flat (fun i => (x.grain i).box.within.low le_rfl)
  empty t h := x.flat (fun i => (x.grain i).box.within.high (by exact_mod_cast h))

@[legal_def 4] def paved : Dust z :=
  ⟨x.cuts.flag easy (mneg z) (mbig z) (by legal), x.cuts.zOn ..⟩

theorem cut (t) : x.paved.val.cut t = x.cross t := x.agrees t

theorem box {r} (h : ∀ i, (x.grain i).Box r) : x.paved.Box r := by
  refine ⟨x.paved.box.integral, ⟨?_,?_⟩⟩
  · intro t a; rw [cut]; exact x.flat (fun i => (h i).within.low a)
  · intro t a; rw [cut]; exact x.flat (fun i => (h i).within.high a)

/-- Project the paved dust. -/
@[legal_def 4] def plant : z.Z.Pt := x.paved.valPt

theorem plant_box (i) (m : i ≤ 1240000) (b : ∀ a, (x.grain a).Box (steps i)) :
    x.plant.box (topS.res (Q i)) := x.paved.val_box i m (x.box b)

theorem plant_flat {d : Dust z} (e : ∀ i, x.grain i = d) :
    x.plant = d.valPt := by
  unfold plant; congr 1
  refine Subtype.ext (HX.Obj.Flag.ext fun t => ?_)
  rw [cut]; exact x.flat (fun i => by rw [e])

theorem blank (e : ∀ i, x.grain i = Dust.null z) : x.plant = 0 := by
  rw [x.plant_flat e,Dust.valPt_null]
