/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.Seed
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Seeding Mix with realizations of aligned vectors

Choose a realization directly on each lane and tag its objects with a lane marker.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {T : Tower} {W : Coh} {a : ℕ}

section
variable [W.Strict]

private def tagged (F : Pen T W.C) (t : ℝ) : Pen T W.C := F.relabel (fun u => (F.obj u).enter t)

private lemma tagged_iso (F : Pen T W.C) (t : ℝ) (D) :
    F.IsoOn (tagged F t) (fun u => (F.obj u).enter t) D :=
  Pen.isoOn_relabel F (fun _ _ => Ob.src_enter ..) fun _ _ => Ob.iso_enter ..

private lemma tagged_obj (F : Pen T W.C) (t : ℝ) (u) :
    (tagged F t).obj u = (F.obj u).tag t :=
  Ob.tgt_enter ..

private lemma tagged_shows [T.Laws] [W.C.Linear KB] {S : C12.Spectrum T W a} [S.Laws]
    {F v} (h : S.Shows F v) (t : ℝ) :
    S.Shows (tagged F t) v := by
  have i := tagged_iso F t F.dom
  have fam := h.family
  apply h.iso (tagged_iso F t _) _ rfl
  refine ⟨i.symm.ex_congr fam.ex rfl rfl, i.symm.linear fam.linear (by rfl), ?_, fam.dom⟩
  intro u hu
  rw [tagged_obj]
  exact (fam.bun hu).of_iso (Ob.enter_on ..) (Ob.iso_enter ..)
end

public theorem seedService : SeedService where
  exists_seed {T W a} _ _ _ S _ := by
    choose F hF hs using fun l : Lane a =>
      S.exists_shows (s := μsupp {l}) (fun _ => color_μsupp) (row a)
    let t : Lane a → ℝ := fun l => μ l 0
    let A := fun l => tagged (F l) (t l)
    have h (l) : S.Shows (A l) (row a) := tagged_shows (hF l) _
    have fam l := (h l).family
    refine ⟨
      A,
      {
        supp := hs
        dom := fun l => (fam l).dom.trans (congrArg Pen.all (hs l))
        ex := fun l => (fam l).ex
        linear := fun l => (fam l).linear
        bundle := fun l => (fam l).bun
        colors := ?_
      },
      h
    ⟩
    intro l u _
    dsimp only [A]
    rw [tagged_obj]
    exact Ob.Colors.tag _ ⟨μ l 0, by simp, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Mix
