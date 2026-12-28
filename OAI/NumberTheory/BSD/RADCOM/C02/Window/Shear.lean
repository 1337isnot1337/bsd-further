/- Modified by the bsd-further project. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Expand

/-!
# Deriving the line stabilizer law from windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02
open OAI.NumberTheory.HeckeWeil.G SlotsLA

namespace SlotsLA

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma only_eq_single (I : Slots) [DecidableEq I] (i : I)
    {T : Type*} [Zero T] (x : T) : I.only i x 0 = Pi.single i x := by
  funext j
  simp [Slots.only, Pi.single_apply]

lemma rect_map_only (I : Slots) (B : Submodule ℚ V)
    (g : I.GLQ) (i j : I) (hg : I.Single g i j) :
    (rect I (I.only i B ⊥)).map (expand V g.toLinearMap) = rect I (I.only j B ⊥) := by
  classical
  obtain ⟨c, hc⟩ := hg
  rw [only_eq_single, only_eq_single] at hc
  have cn : c ≠ 0 := by
    rintro rfl
    rw [Pi.single_zero, map_eq_zero_iff _ g.injective] at hc
    simpa using congrFun hc i
  let put := LinearMap.single ℚ (fun _ : I => V)
  have eq : (expand V g.toLinearMap).comp (put i) = c • put j := by
    apply LinearMap.ext
    intro v
    funext k
    simp only [put, LinearMap.comp_apply, LinearMap.single_apply, LinearMap.smul_apply,
      Pi.smul_apply, expand_single, LinearEquiv.coe_coe, hc]
    by_cases hk : k = j
    · subst k; simp
    rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, zero_smul, smul_zero]
  rw [rect_only, rect_only, ← Submodule.map_comp, eq, Submodule.map_smul _ _ c cn]

end SlotsLA

namespace Cell

variable
  {X : Type*} {Pt : Slots → Type*} [∀ I, Lattice (Pt I)]
  {c : Cell Pt} {pack : ∀ I : Slots, (I → X) → Pt I}

theorem Win.mix_only
    {x u : X} (w : c.Win (basedEnd pack u) (basedEnd pack x))
    (b : c.Based pack)
    (I : Slots) (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    : c.mix I g (pack I (I.only i x u)) = pack I (I.only j x u) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := w
  have t := d.mix I g (d.rel_only b I i)
  rw [rect_map_only _ _ _ i j hg] at t
  exact d.uniq t (d.rel_only b I j)

end Cell
end OAI.NumberTheory.BSD.RADCOM.C02

namespace OAI.NumberTheory.HeckeWeil.G.Web

open OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [BlockData W]

theorem Windows.mix_only
    (w : W.Windows) (b : W.BaseData)
    (I : Slots)
    {A : F}
    (g : I.GLQ) (i j : I) (hg : I.Single g i j)
    (x u : W A) (h : u ≤ x)
    : mix I g (stack I (I.only i x u)) = stack I (I.only j x u) :=
  Cell.Win.mix_only (pack := W.pack A) (w u x h) (b.based A) I g i j hg

end OAI.NumberTheory.HeckeWeil.G.Web
