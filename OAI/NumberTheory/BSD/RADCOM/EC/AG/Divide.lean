/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle
import OAI.NumberTheory.BSD.RADCOM.EC.H.Divisor
import OAI.NumberTheory.BSD.RADCOM.EC.H.BoundaryLES
import OAI.NumberTheory.BSD.RADCOM.EC.H.Zero
import OAI.NumberTheory.BSD.RADCOM.EC.H.Raw

/-!
# Division by Cartier sections

A section vanishing on a Cartier divisor lifts through multiplication by
its defining section. We use exactness on Čech cocycles in degree zero.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A} {L M : Line X} {s t : X.Fn}
variable {m : Type} [Fintype m] [DecidableEq m] {V : Bundle X m} {b : Matrix m Unit X.Fn}

public section

namespace Space.Cartier

open Cech in
theorem divide_twist
    [X.Admissible]
    (hc : X.Cartier s) (hs : s ∈ L.sects) (hb : b ∈ (V.twist L).sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0)
    : ∃ a ∈ V.sects, s • a = b := by
  have mul := Bundle.smul_mem hs V.one_mem
  have seq := Bundle.ChartSESFamily.of_divisor mul (hc.divisor hs).family hs rfl
  let D := L.V hs
  let z := zSection (V.twist L) (fam X) ⟨b, hb⟩
  -- The restriction of z to the zero locus of s vanishes on every chart.
  obtain ⟨c, hmul⟩ := (seq.ses (atlas_fam X)).liftZ z (by
    funext i
    change (Bundle.cxPre D.ι ((V.twist L).pull D.ι).one_mem (fam X)).f 0 z.val = 0
    apply cochain_ext
    intro w R x hx
    rw [Bundle.read_pre, read_zero, Mat.map_one, Matrix.one_mul]
    exact hz x.1 x.2)
  -- The lifted cocycle glues to a section of V.
  obtain ⟨a, rfl⟩ := zSection_surj V (atlas_fam X).covers c
  refine ⟨a.val, a.property, Mat.fn_ext ?_⟩
  intro R x
  obtain ⟨w, hw⟩ := meet_one_covers (atlas_fam X).covers x
  have e := congrArg (fun d => read d.val w x hw) hmul
  rw [Cx.Map.z_val, read_map, Mat.map_smul, Mat.map_one, Matrix.smul_mul, Matrix.one_mul] at e
  rw [Mat.map_smul]
  exact e

theorem divide_sect
    [X.Admissible]
    (hc : X.Cartier s) (hs : s ∈ L.sects) (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0)
    : ∃ a ∈ (V.twist (-L)).sects, s • a = b :=
  hc.divide_twist hs (by rw [Bundle.twist_twist, neg_add_cancel, Bundle.twist_zero]; exact hb) hz

theorem cancel_sect (hc : X.Cartier s) (hb : b ∈ V.sects) (h : s • b = 0) : b = 0 :=
  Bundle.eq_zero_of_cartier hc hb h

theorem divide_line
    [X.Admissible]
    (hc : X.Cartier s) (hs : s ∈ L.sects) (ht : t ∈ M.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → t x = 0)
    : ∃ u ∈ (M - L).sects, s * u = t := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects := (M.mem_bundle_sects).mpr ht
  obtain ⟨a, ha, e⟩ := hc.divide_sect hs hb (fun x h => Matrix.ext fun _ _ => hz x h)
  rw [Line.twist_bundle, add_comm, ← sub_eq_add_neg, Line.mem_bundle_sects] at ha
  exact ⟨_, ha, Matrix.ext_iff.mpr e () ()⟩

theorem cancel_line (hc : X.Cartier s) (ht : t ∈ M.sects) (h : s * t = 0) : t = 0 := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects := (M.mem_bundle_sects).mpr ht
  exact Matrix.ext_iff.mpr (hc.cancel_sect hb (Matrix.ext fun _ _ => h)) () ()

end Space.Cartier

end
end OAI.NumberTheory.BSD.RADCOM.AG
