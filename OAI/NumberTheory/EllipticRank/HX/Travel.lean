/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {A B D H : kx.Wire}

namespace Zone
variable {U V : C.Zone A}

/-- Symmetric distance between cuts/zones (also dimension of join minus dimension of meet). -/
def delta (U V : C.Zone A) : G.R := U.leak V + V.leak U

@[legal] theorem legal_delta : Legal (@delta G kx C) := by unfold delta; legal

theorem delta_nonneg (U V : C.Zone A) : 0 ≤ U.delta V :=
  add_nonneg (leak_nonneg ..) (leak_nonneg ..)

theorem delta_comm (U V : C.Zone A) : U.delta V = V.delta U := add_comm ..

@[simp] theorem delta_zero : U.delta V = 0 ↔ U = V := by
  rw [delta, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..), leak_eq_zero,
    leak_eq_zero, le_antisymm_iff.symm]

@[simp] theorem delta_self (U : C.Zone A) : U.delta U = 0 := delta_zero.mpr rfl

theorem delta_sup (U V : C.Zone A) :
    U.delta V = 2 * (U ⊔ V).dim - U.dim - V.dim := by
  rw [delta, leak_eq, leak_eq, sup_comm V]
  ring

theorem delta_inf (U V : C.Zone A) :
    U.delta V = U.dim + V.dim - 2 * (U ⊓ V).dim := by
  rw [delta, leak, leak, inf_comm V]
  ring

theorem delta_sort (U V W Z : C.Zone A) :
    (U ⊓ V).delta (W ⊓ Z) + (U ⊔ V).delta (W ⊔ Z) ≤ U.delta W + V.delta Z := by
  simp only [delta_inf]
  rw [inf_inf_inf_comm U V W Z]
  have d : (U ⊓ W) ⊔ (V ⊓ Z) ≤ (U ⊔ V) ⊓ (W ⊔ Z) :=
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  linarith [dim_inf_add_sup U V, dim_inf_add_sup W Z, dim_inf_add_sup (U ⊓ W) (V ⊓ Z), dim_mono d]

end Zone

namespace Obj.Sub
variable {X Y : C.Obj}

variable {U V : X.Sub}

@[simp] theorem delta_zero : U.delta V = 0 ↔ U = V := by
  rw [delta, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..), leak_eq_zero,
    leak_eq_zero, le_antisymm_iff.symm]

theorem delta_sup (U V : X.Sub) :
    U.delta V = 2 * (U ⊔ V).dim - U.dim - V.dim := by
  rw [delta, leak_eq, leak_eq, sup_comm V]
  ring

theorem delta_inf (U V : X.Sub) :
    U.delta V = U.dim + V.dim - 2 * (U ⊓ V).dim := by
  rw [delta, leak, leak, inf_comm V]
  ring

@[simp] theorem delta_zone (U V : X.Sub) :
    U.zone.delta V.zone = U.delta V := by rw [Zone.delta, leak_zone, leak_zone]; rfl

theorem delta_sort (U V W Z : X.Sub) :
    (U ⊓ V).delta (W ⊓ Z) + (U ⊔ V).delta (W ⊔ Z) ≤ U.delta W + V.delta Z := by
  simpa only [← zone_inf, ← zone_sup, delta_zone] using
    Zone.delta_sort U.zone V.zone W.zone Z.zone

theorem delta_prod (U : X.Sub) (V : Y.Sub) (W : X.Sub) (Z : Y.Sub) :
    (U.prod V).delta (W.prod Z) = U.delta W + V.delta Z := by
  simp only [delta, leak_prod]
  ring

@[simp] theorem delta_top (U : X.Sub) : U.delta ⊤ = X.dim - U.dim := by simp [delta]

theorem delta_of_le (h : U ≤ V) : U.delta V = V.dim - U.dim := by
  rw [delta_inf, inf_eq_left.mpr h]
  ring

end Obj.Sub

namespace Hom
variable {X Y : C.Obj}

theorem Surjective.delta_preimage {f : X ⟶ₕ Y} (h : f.Surjective) (U V : Y.Sub) :
    (f.preimage U).delta (f.preimage V) = U.delta V := by
  simp [Obj.Sub.delta, h.leak_preimage]
