/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Broadcast

/-!
# Lot bounds at a hub
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {K R : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ} {s t : Finset Plane} {g : Gen K R}
variable {J : ℝ}

namespace Gen.Ctx

/-- Sites in the zone plus the row site. -/
def market (r : ℝ) (s : Finset Plane) (a : Site) := insert a (zone r s)

lemma market_ne (r : ℝ) (s : Finset Plane) (a : Site) : (market r s a).Nonempty :=
  Finset.insert_nonempty ..

lemma cloud0 (r : ℝ) : cloud r 0 = 0 := by simp [cloud]

lemma zone_base (r : ℝ) (s : Finset Plane) : (0 : Site) ∈ zone r s :=
  Finset.mem_image.mpr ⟨0, Finset.mem_insert_self .., cloud0 _⟩

lemma market_low (r : ℝ) (s : Finset Plane) (a : Site) :
    ‖a‖ ≤ width (market r s a) := by
  rw [← dist_zero_right a, ← width_pair]
  exact width_mono (Finset.insert_subset_insert _ (Finset.singleton_subset_iff.mpr (zone_base ..)))

omit [Field K] [Finite R]

lemma zone_supp (ig : g.In s) (r : ℝ) :
    (g.view.map (cloud r)).supp ⊆ zone r s := by
  rw [View.supp_map]
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_insert.mpr (ig hx))

lemma market_supp (ig : g.In s) (r : ℝ) (a : Site) :
    (g.place r a).supp ⊆ market r s a := by
  refine (View.supp_prod ..).trans ?_
  rintro b (h | h)
  · rw [show b = a from View.supp_atom _ _ h]; exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (zone_supp ig r h)

end Gen.Ctx

open Ctx

namespace Price
variable (P : Price Site C) (r)
variable {I : Type}

/-- Fee prices on label fibers. -/
def bLots (g : Gen K R) (a : Site) (w : R → ℝ) (f : R × g.X → I) :=
  P.lots (g.place r a) (pairScore w g.s) g.tensor f

omit [Finite R] in
lemma row_hub (g : Gen K R) (a : Site) (l : R → I) :
    Known (g.place r a) g.tensor (l ∘ Prod.fst) a :=
  fun _ _ _ _ e => congrArg l (e.1 rfl)

lemma band_empty [IsEmpty R] (g : Gen K R) (a : Site) (w : R → ℝ) :
    P.band r g a w = ⊥ := by rw [band, Subsingleton.elim g.tensor 0, P.sc_zero]

lemma band_const (g : Gen K R) (J c : ℝ) :
    P.band r g (hub J) (fun _ => c) = P.hubPrice r g J + ↑c := by
  simpa [hub_band] using P.band_add r g (hub J) 0 c

end Price

end OAI.NumberTheory.HeckeWeil.T
