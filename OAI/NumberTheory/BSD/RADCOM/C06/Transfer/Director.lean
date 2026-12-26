/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CastingProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Generate
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.ProjRight
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Inherited
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PropagationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SightProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PadSteps
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic

/-!
# Building the movie
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

section

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable
  {C : Sheet} [C.Length]
  {M : Meter W} {d : State W P E} {r : Rep M.Q C} (hd : d.Valid 1) (free : Free (d.play M) r)

include hd in
theorem Pads.ranks {k : Deck C W P} (hk : Pads d r k) : k.Ranks := by
  intro S s A hA
  rw [(hk (offset_width hA)).rk, hd.rk hA, one_mul]

include hd free

theorem deck_exists [WallDetTheory]
    : ∃ k, Pads d r k := by
  have one A : ∃ (F : C.Map (W.R P)) (_ : F.Total) (_ : F.PP), Width A → IsPad d r A F := by
    by_cases h : Width A
    · obtain ⟨F, t, p, rep, rk⟩ := free.extend (hd.atWidth M h) _ (atWidth_cost M hd h)
      exact ⟨F, t, p, fun _ => ⟨rep, fun S => (rk S).trans (mul_comm ..)⟩⟩
    · obtain ⟨F, t, p, -⟩ := free.extend (hd.play M) 1 (fun _ => (one_mul _).symm)
      exact ⟨F, t, p, fun v => (h v).elim⟩
  choose F t p ok using one
  exact ⟨{ pad := F, total := t, pp := p }, fun A => ok A⟩

theorem records {k : Deck C W P} (hk : Pads d r k) {π : Projections W E} (spot : Spotlight d M π)
    : ∃ x : Movie k E, Records d r π x := by
  have s (u : Atom) (A) (hu : u.Valid) (hA : Width A)
      : ∃ f, Natural (k.pad A) (k.pad (u.go A)) f ∧ ∀ l, f (r.ob l) = d.atStep M u A l := by
    have h := hd.atStep M hu hA
    rw [← (hk hA).rep, ← (hk (hu.go hA)).rep] at h
    obtain ⟨η, e⟩ := free.trans _ _ h
    exact ⟨_, .of_trans η, e⟩
  have v (A B w v g b) (hA : Width A) (hv : Row v)
      : ∃ f,
        Natural (k.slot A B w) (k.slot A B w) f ∧ ∀ l, f (r.ob l) = atView M π A B w v g b l := by
    have h := spot hA hv B w g b
    rw [← (hk hA).rep] at h
    obtain ⟨η, e⟩ := free.trans (k.slot A B w) (k.slot A B w) h
    exact ⟨_, .of_trans η, e⟩
  have : Nonempty (W.R P).Arr := ⟨Ob.id 0⟩
  have : Nonempty W.G.Arr := ⟨Ob.id 0⟩
  choose! f hf using s
  choose! p hp using v
  exact ⟨
    ⟨f, p, fun hu _ hA => (hf _ _ hu hA).1, fun hA hv _ _ _ _ => (hp _ _ _ _ _ _ hA hv).1⟩,
    hk,
    fun hu _ hA => (hf _ _ hu hA).2,
    fun hA hv _ _ _ _ => (hp _ _ _ _ _ _ hA hv).2
  ⟩

/-- The stars generate because every base lane has zero deviation. Stacking on such a lane
only renames the axes, so the recorded movie inherits the right action on its coefficient. -/
private theorem generates_stars [JetLaw] [WallDetTheory] [C.Ab] [C.Ranked]
    {π : Projections W E} {k : Deck C W P} {x : Movie k E}
    (ids : IdEdges M.coeff) (sharp : π.Sharp d) (hx : Records d r π x) :
    Generates (x.Star M (d.cash M)) := by
  intro p init
  refine generates_base hd ids free p ?_
  intro S hS
  refine init S ?_
  obtain ⟨l, eq, rfl⟩ := hS
  let e := (Lane.arity l.1).up
  let Y := M.coeff.ob l.2
  have stack (A) : Lane.stack l.1 A = A.ren e := by rw [Lane.stack, eq, zero_add]
  have base : x.Inherits (r.ob l) (d.right Y) (π.right Y) Y.rk e := by
    refine ⟨by simpa using hd.right Y, sharp.right hd Y, ⟨?_, ?_⟩, ?_⟩
    · intro A v
      have h : Realizes (k.pad A) r _ := (hx.pads v).rep
      refine (h.ob l).trans ?_
      change d.ob (Lane.stack l.1 A) ⋆[W.ract P] Y = _
      rw [stack]; rfl
    · intro u hu A v
      refine (hx.step hu v l).trans ?_
      rw [State.atStep, stack]; rfl
    · intro A v ha hv B w g b
      rw [hx.view ha hv, atView, stack]; rfl
  refine base.star ?_ (hd.cash_right Y M)
  -- At width zero the pad realizes the original play, whose rank is known on every lane.
  have pad := hx.pads Width.zero
  have zero : Realizes (k.pad 0) r (d.atWidth M 0) := pad.rep
  have h := pad.rk (r.ob l)
  rw [zero.ob l, State.atWidth_zero, State.play_rk, eq, hd.rk_zero, one_mul, mul_one] at h
  exact h.symm

public theorem studio [JetLaw] [PacketRF.Pricing] [WallTheory]
    [W.Scaled] [C.Ab] [C.Ranked]
    (ext : Optimization.Extreme (attainable W P E M) (d.cash M)) (ids : IdEdges M.coeff) :
    HasStudio d r := by
  refine ⟨deck_exists hd free, fun k hk => ?_⟩
  obtain ⟨π, sharp, spot⟩ := sight M hd
  obtain ⟨x, hx⟩ := records hd free hk spot
  exact ⟨π, x, hx, Movie.Origin.all ⟨ext, hk.ranks hd, generates_stars hd free ids sharp hx⟩⟩

end

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
