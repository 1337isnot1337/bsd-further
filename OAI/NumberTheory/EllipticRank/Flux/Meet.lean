/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Flux.Unwrap
import OAI.NumberTheory.RankCircuits.HX.MeetOn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

theorem release_mono : Monotone (b.release (I := I)) :=
  fun _ _ h => Sector.openAt_mono (b.reveal_le_iff.mpr h)

theorem shell (U : (b.tray.pow I).Sub) :
    b.Codes (b.wrap (b.release U)) (b.release U) := by
  apply codes_wrap
  · rw [← b.codes_bot.release]
    exact b.release_mono bot_le
  · rw [← b.codes_top.release]
    exact b.release_mono le_top

/-- An intersection of coding cuts over an internal set of indices is a coding cut. -/
private theorem codes_meetOn {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Codes (v i) (b.release (v i))) (p : IPred J) (l : Legal v := by legal) :
    b.Codes (Sub.meetOn v p) (b.release (Sub.meetOn v p)) := by
  have k := b.shell (Sub.meetOn v p)
  have e : b.wrap (b.release (Sub.meetOn v p)) = Sub.meetOn v p := by
    apply le_antisymm
    · refine Sub.le_meetOn ?_ l
      intro i hi
      exact (k.le_iff (h i)).mpr (b.release_mono (Sub.meetOn_le hi))
    · rw [← b.reveal_le_iff, k]
      exact Sector.sub_envelope _
  rwa [e] at k

/-- Coding cuts closed under meet (least enclosing pair). -/
theorem codes_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Codes (v i) (b.release (v i))) (l : Legal v := by legal) :
    b.Codes (Sub.meet v) (b.release (Sub.meet v)) := by
  simpa only [Sub.meetOn_full] using b.codes_meetOn h IPred.fullP

variable [compileScale.Small I] [compileScale.Small J]

/-- Tightness by telescoping slack: meeting with tight pair
  can't increase slack significantly. -/
theorem valid_meet {v : J → (b.tray.pow I).Sub}
    (h : ∀ i, b.Valid (v i)) (l : Legal v := by legal) : b.Valid (Sub.meet v) := by
  have codes p := b.codes_meetOn (v := v) (fun i => (h i).1) p l
  have t := ipred_telescope_thru (show compileScale ≤ z.G by xrtrop)
    (fun p => b.slack (b.release (Sub.meetOn v p)))
    (fun p i _ => by
      rw [Sub.meetOn_plus v i p l, ((codes p).inf (h i).1).release]
      have c := (h i).2.2.2
      unfold Crisp at c
      xrtrop only [c, b.submod (b.release (Sub.meetOn v p)) (b.release (v i)),
        b.nn (b.release (Sub.meetOn v p) ⊔ b.release (v i))])
  rw [Sub.meetOn_full, Sub.meetOn_empty, b.codes_top.release, slack_n] at t
  have c := b.codes_meet (fun i => (h i).1)
  refine ⟨c, c.of_crisp ?_⟩
  unfold Crisp
  xrtrop only [t, b.nn (b.release (Sub.meet v))]
