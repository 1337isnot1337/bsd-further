/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.ProveEnhanced

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

open OAI.NumberTheory.BSD.RADCOM.First

variable {f : Value A B}

namespace Quasi

variable [ProjLaw G] [EA G]

/-- Action on local windows for any quasi-additive map of labels. -/
def winPull (hf : Quasi f) (t : ℝ) :
    Pull (Win (Em G B) t) (Win (Em G A) t) where
  map x := ⟨pull 0 f x.val, hf.pull_cap (le_max_right ..) x.cap⟩
  comap y := ⟨push (max t 0) f y.val, hf.push_cap (le_max_right ..) y.cap⟩
  gap_map x y := hf.gap_pull_push y.cap.1 x.cap.2

end Quasi

namespace Sys
variable [RecognitionAPI.{1}]
    {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]

/-- The arrow associated to a quasi-additive label map. Pull on cuts acts
contravariantly. -/
def quasiArrow (hf : Quasi f) : Arrow (S.arith B) (S.arith A) where
  map := pullObj f
  comap := pushObj f
  gap_map := hf.gap_pullObj_pushObj
  pay x y := by
    simpa only [Finset.sum_empty, ENNReal.ofReal_zero, add_zero] using
      S.enhanced hf x y ∅ (fun _ => 0) (fun _ _ => le_rfl)
  loc _ := hf.winPull
  loc_widen _ _ _ _ _ := Win.ext rfl
  loc_red v t x := by
    change pull 0 f ((S.arith B).spec v x t) ≤ (S.arith A).spec v (pullObj f x) t
    exact S.specialization hf _ _ _
  det := S.enhanced hf

end Sys
end OAI.NumberTheory.HeckeWeil.Ent
