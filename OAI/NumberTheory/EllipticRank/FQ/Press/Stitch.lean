/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Slab

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Press.Slab
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {W : Type} {α : W → Type} {P : Ports} {x y : Slab α}

theorem ahead {H : ℝ} (hx : x.Clamp H) : Test.exact (-H) id ≤ x.c.reveals (P := P) x.s :=
  (Ctx.exact_rev ..).trans (Ctx.reveals_mono fun i => (abs_le.mp (hx i)).1)

/-- A cold step of depth `d` shifts every read by `d`. -/
theorem stitch_shift {c : Ctx α} (t : Test P c.Ω) (d : ℝ) :
    t.Stitch (Tape.step c d (P := Clock.dry)).scene (t.shift d) := by
  simpa using Test.Stitch.carry t id 0 d (by simp : (t.pull id).shift 0 ≤ t)
    (Tape.step_read c d id (P := Clock.dry))

/-- Group the starts of `y` with its own test. Only this summand moves under the shift. -/
private theorem scene_mixed (x y : Slab α) (t : Test P (x.A × y.A)) (u : Test P y.A) :
    ((x.prod y).play (t + u.pull Prod.snd)).scene =
      ((x.c.reveals x.s).pull Prod.fst + t.pull (x.prod y).code) +
        (y.play u).scene.pull Prod.snd := by
  simp [prod, Ctx.reveals_prod, Function.comp_def]
  ac_rfl

/-- Only the second component changes when its starts and its test move together. -/
private theorem scene_mixed_late (x y : Slab α) (t : Test P (x.A × y.A)) (u : Test P y.A)
    (d : ℝ) :
    ((x.prod (y.late d)).play (t + (u.shift d).pull Prod.snd)).scene =
      ((x.c.reveals x.s).pull Prod.fst + t.pull (x.prod y).code) +
        ((y.play u).scene.shift d).pull Prod.snd := by
  have h := scene_mixed x (y.late d) t (u.shift d)
  rw [scene_late] at h
  exact h

/--
Push the leading y-test and y starts later while keeping the mixed test on x,y;
use cold y step (and cold x step to zero).
-/
theorem wall_plain (t : Test P (x.A × y.A)) (u : Test P y.A) (d : ℝ) (hd : 0 ≤ d)
    : ((x.prod y).play (t + u.pull Prod.snd)).scene.Stitch
      (((0 : Tape x.c Clock.dry).prod (.step y.c d)).scene)
      ((x.prod (y.late d)).play (t + (u.shift d).pull Prod.snd)).scene := by
  rw [scene_mixed, scene_mixed_late]
  apply Test.Stitch.add
  · -- Both cold starts are nonnegative, so they retain the mixed test unchanged.
    refine .left Test.fst_le fun r _ => (Tape.step_read (x.c.prod y.c) 0 r.fn).trans ?_
    rw [Tape.step_scene, Tape.scene]
    refine le_trans (Ctx.reveals_mono ?_) Test.fst_le
    rintro (i | j)
    · exact le_rfl
    · exact hd
  · rw [Tape.prod_scene]
    exact ((stitch_shift (y.play u).scene d).pull Prod.snd).up Test.snd_le Test.snd_le

/--
As `wall_plain`, but recover the mixed test on `(x,0)`:
the later y starts supply y by that horizon; use additivity.
-/
theorem wall
    {t : Test P (x.A × y.A)}
    (u : Test P y.A) (ht : t.Additive)
    {B H} (lt : t.Bounded B) (hy : y.Clamp H)
    {d} (hd : 0 ≤ d) (far : B ≤ -H + d)
    : ((x.prod y).play (t + u.pull Prod.snd)).scene.Stitch
      (((0 : Tape x.c Clock.dry).prod (.step y.c d)).scene)
      (((x.play (t.pull (fun a => (a, 0)))).prod ((y.late d).play (u.shift d))).scene) := by
  apply (wall_plain t u d hd).down
  rw [Tape.prod_scene, scene_play x, Test.add_pull]
  rw [scene_mixed_late, scene_late]
  refine Test.add_le.mpr ⟨Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, ?_⟩, Test.snd_le⟩
  -- Subtract the contribution of (0,y), known from the shifted starts alone.
  let pair : (x.prod y).c.Ω → x.A × y.A := (x.prod y).code
  let right (p : (x.prod y).c.Ω) : x.A × y.A := (0, y.code p.2)
  have read : Test.exact (-H + d) id ≤ ((y.play u).scene.shift d) := by
    rw [← Test.exact_shift]
    exact Test.shift_mono ((ahead hy).trans Test.fst_le) d
  have known : t.pull right ≤ ((y.play u).scene.shift d).pull Prod.snd :=
    (lt.mono far).pull_le fun _ _ h => congrArg (fun v => ((0 : x.A), y.code v)) (h.pull.eq read)
  have split : (fun p : (x.prod y).c.Ω => (x.code p.1, (0 : y.A))) = pair - right := by
    funext p
    exact Prod.ext (sub_zero _).symm (sub_self _).symm
  rw [Test.pull_pull, Test.pull_pull]
  change t.pull (fun p : (x.prod y).c.Ω => (x.code p.1, 0)) ≤ _
  rw [split]
  exact ht.sub (Test.snd_le.trans Test.fst_le) (known.trans Test.snd_le)

abbrev twist (x y : Slab α) (f : x.Hom y) : (x.prod y).Hom y :=
  AddMonoidHom.snd _ _ - f.comp (AddMonoidHom.fst ..)

abbrev mix (x y : Slab α) (f : x.Hom y) := twist x y f ∘ (x.prod y).code

/--
Fresh signal interpolation. Shift y earlier — thus at these earlier depths
also have y dawn and test on `y-fx` (thanks to x start). Stitch with cold `y-fx` at
difference depth, thus get dawn and test on `y-fx` at original depths. Also x start;
hence y start by timeliness.
-/
theorem push
    {t : Test P y.A} (ht : t.Additive)
    {B H K} (lt : t.Bounded B) (hx : x.Clamp H) (hy : y.Clamp K)
    {f : x.Hom y} (hf : x.Timely y f)
    {d : ℝ} (far : max K B + -d ≤ -H)
    : ((x.play 0).prod ((y.late (-d)).play (t.shift (-d)))).scene.Stitch
      (Tape.tap _ d (mix x y f) (P := Clock.dry)).scene
      ((x.prod y).play (t.pull (twist x y f))).scene := by
  let u := y.dawn + t
  let m := mix x y f
  let n (p : (x.prod y).c.Ω) := f (x.code p.1)
  let k (p : (x.prod y).c.Ω) := y.code p.2
  let b := (Tape.tap _ d m (P := Clock.dry)).scene
  let r := (x.c.reveals (P := P) x.s).pull (fun w : (x.prod y).c.Ω => w.1)
  have v : (y.play t).scene = u.pull y.code := by simp [u]
  rw [Tape.prod_scene, scene_play x, Test.zero_pull, add_zero, scene_late, v, Test.pull_shift,
    Test.pull_pull]
  let a := r + (u.shift (-d)).pull k
  have i : a.Stitch b r :=
    .left Test.fst_le fun _ _ => (Tape.zero_read (x.prod y).c _).trans (Tape.zero_le_tap ..)
  have bound : (u.shift (-d)).Bounded (-H) := by
    have : u.Bounded (max K B) :=
      Test.bounded_add.mpr ⟨hy.dawn.mono (le_max_left ..), lt.mono (le_max_right ..)⟩
    exact (this.shift _).mono far
  -- The starts of x alone determine the shifted test on f x.
  have known : (u.shift (-d)).pull n ≤ r :=
    bound.pull_le fun _ _ h => congrArg (f ∘ x.code) (h.pull.eq (ahead hx))
  have ready : (u.pull m).shift (-d) ≤ a := by
    rw [Test.pull_shift]
    exact ((y.dawn_additive.add ht).shift _).sub (f := k) Test.snd_le (known.trans Test.fst_le)
  have o : a.Stitch b (u.pull m) := by
    have p := Test.Stitch.carry u m (-d) d ready (show _ ≤ b from Tape.tap_read ..)
    rw [neg_add_cancel, Test.shift_zero] at p
    exact p
  apply (i.add o).down
  rw [scene_play, Test.pull_pull]
  change _ ≤ r + (y.dawn + t).pull m
  rw [Test.add_pull]
  dsimp only [prod]
  rw [Ctx.reveals_prod, ← dawn_read y, Test.pull_pull]
  refine Test.add_le.mpr ⟨Test.add_le.mpr ⟨Test.fst_le, ?_⟩, Test.snd_le.trans Test.snd_le⟩
  have nn : (y.dawn (P := P)).pull n ≤ r := by
    simpa [r] using! Test.pull_mono (Test.pull_mono (hf P) x.code) (@Prod.fst _ y.c.Ω)
  change (y.dawn.pull k) ≤ _
  rw [show k = m + n from (sub_add_cancel k n).symm]
  exact y.dawn_additive.plus (Test.fst_le.trans Test.snd_le) (nn.trans Test.fst_le)
