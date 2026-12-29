/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Hom

open NSA Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {s : Obs G}

/-- Graph restricted to a subspace of the domain. -/
@[legal_def 3] def graphOver (f : X ⟶ₕ Y) (U : X.Sub) : (X ×ₕ Y).Sub := f.graph ⊓ U.prod ⊤

@[simp] theorem mem_graphOver {f : X ⟶ₕ Y} {U : X.Sub} {z : (X ×ₕ Y).El s} :
    z ∈ₕ f.graphOver U ↔ z.fst ∈ₕ U ∧ f z.fst = z.snd := by
  simp [graphOver]; exact and_comm

variable (f : X ⟶ₕ Y) (U : X.Sub)

@[simp] theorem graphOver_top : f.graphOver ⊤ = f.graph := by ext; simp

theorem graphOver_eq_image :
    f.graphOver U = ((id X).pair f).image U := by
  ext
  simp [hx_mem, El.ext_iff]

@[simp] theorem fst_image_graphOver :
    (fst X Y).image (f.graphOver U) = U := by ext; simp [hx_mem,El.exists_pair]

@[simp] theorem snd_image_graphOver :
    (snd X Y).image (f.graphOver U) = f.image U := by ext; simp [hx_mem,El.exists_pair]

/-- The first coordinate determines a point of the restricted graph. -/
theorem graphOver_inf_ker_fst :
    f.graphOver U ⊓ (fst X Y).ker = ⊥ := by
  have h : ((id X).pair f).preimage (fst X Y).ker = ⊥ := by
    ext x
    simp
  rw [graphOver_eq_image, ← image_inf_preimage, h, inf_bot_eq, image_bot]

@[simp] theorem dim_graphOver : (f.graphOver U).dim = U.dim := by
  simpa [graphOver_inf_ker_fst] using
    ((fst X Y).dim_inf_ker_add_image (f.graphOver U)).symm

theorem graphOver_comp (g : Y ⟶ₕ Z) :
    (g.comp f).graphOver U = ((id X).prod g).image (f.graphOver U) := by
  ext; simp [hx_mem,El.exists_pair,El.ext_iff]

theorem graph_comp_eq_image (g : Y ⟶ₕ Z) :
    (g.comp f).graph = ((id X).prod g).image f.graph := by
  simpa using f.graphOver_comp ⊤ g

end OAI.NumberTheory.RankCircuits.HX.Hom
