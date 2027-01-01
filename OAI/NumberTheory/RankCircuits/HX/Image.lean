/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Hom

/-!
# Images and kernels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

namespace Hom

@[legal_def 3] def image (f : X ⟶ₕ Y) (U : X.Sub) : Y.Sub := f.graph.relImage U
@[legal_def 3] def preimage (f : X ⟶ₕ Y) (V : Y.Sub) : X.Sub := f.graph.relPreimage V
@[legal_def 3] def ker (f : X ⟶ₕ Y) : X.Sub := f.preimage ⊥
@[legal_def 3] def range (f : X ⟶ₕ Y) : Y.Sub := f.image ⊤
@[legal_def 3] def rank (f : X ⟶ₕ Y) : G.R := f.range.dim

variable {f : X ⟶ₕ Y} {U U' : X.Sub} {V V' : Y.Sub} {x : X.El s} {y : Y.El s}

@[hx_mem] theorem mem_image : y ∈ₕ f.image U ↔ ∃ x ∈ₕ U, f x = y := by
  simp [image,hx_mem]

@[simp] theorem mem_preimage : x ∈ₕ f.preimage V ↔ f x ∈ₕ V := by
  simp [preimage,hx_mem]

@[simp] theorem mem_ker : x ∈ₕ f.ker ↔ f x = 0 := by simp [ker]

@[hx_mem] theorem mem_range : y ∈ₕ f.range ↔ ∃ x, f x = y := by simp [range,hx_mem]

theorem mem_image_of_mem (f : X ⟶ₕ Y) (hx : x ∈ₕ U) : f x ∈ₕ f.image U :=
  mem_image.mpr ⟨x,hx,rfl⟩

@[simp] theorem apply_mem_range (f : X ⟶ₕ Y) (x : X.El s) : f x ∈ₕ f.range :=
  mem_range.mpr ⟨x,rfl⟩

theorem image_leAt : f.image U ⊆[s] V ↔ U ⊆[s] f.preimage V := by
  simp [Sub.leAt_iff, hx_mem]

theorem image_le : f.image U ≤ V ↔ U ≤ f.preimage V := by
  rw [← leAt_top, image_leAt,leAt_top]

theorem image_le_iff :
    f.image U ≤ V ↔ ∀ ⦃x : X.El ⊤⦄, x ∈ₕ U → f x ∈ₕ V := by
  simp [hx_mem, Sub.le_iff]

theorem map_mem (h : f.image U ≤ V) (hx : x ∈ₕ U) : f x ∈ₕ V :=
  h (f.mem_image_of_mem hx)

variable (f)

theorem gc : GaloisConnection f.image f.preimage := fun _ _ => image_le

theorem image_mono (h : U ≤ U') : f.image U ≤ f.image U' := f.gc.monotone_l h
theorem preimage_mono (h : V ≤ V') : f.preimage V ≤ f.preimage V' := f.gc.monotone_u h

@[simp] theorem image_bot : f.image ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem preimage_top : f.preimage ⊤ = ⊤ := f.gc.u_top
@[simp] theorem image_top : f.image ⊤ = f.range := rfl
@[simp] theorem preimage_bot : f.preimage ⊥ = f.ker := rfl

theorem image_sup (U U' : X.Sub) :
    f.image (U ⊔ U') = f.image U ⊔ f.image U' := f.gc.l_sup

theorem preimage_inf (V V' : Y.Sub) :
    f.preimage (V ⊓ V') = f.preimage V ⊓ f.preimage V' := f.gc.u_inf

theorem image_inf_preimage (U : X.Sub) (V : Y.Sub) :
    f.image (U ⊓ f.preimage V) = f.image U ⊓ V := by
  ext
  simp [hx_mem]
  grind

theorem preimage_sup_image (V : Y.Sub) (U : X.Sub) :
    f.preimage (V ⊔ f.image U) = f.preimage V ⊔ U := by
  ext x
  simp [hx_mem]
  constructor
  · rintro ⟨y,h,z,k,e⟩
    refine ⟨x-z, ?_, z,k,sub_add_cancel ..⟩
    rwa [apply_sub, ← e, add_sub_cancel_right]
  · rintro ⟨x₁,h,x₂,k,rfl⟩
    exact ⟨_,h,x₂,k,by simp⟩

theorem image_preimage (V : Y.Sub) : f.image (f.preimage V) = f.range ⊓ V := by
  simpa using f.image_inf_preimage ⊤ V

theorem preimage_image (U : X.Sub) : f.preimage (f.image U) = f.ker ⊔ U := by
  simpa using f.preimage_sup_image ⊥ U

theorem ker_le_preimage (V : Y.Sub) : f.ker ≤ f.preimage V :=
  f.preimage_mono bot_le

theorem image_le_range (U : X.Sub) : f.image U ≤ f.range := f.image_mono le_top

theorem id_image (U : X.Sub) : (id X).image U = U := by ext; simp [hx_mem]

theorem image_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (U : X.Sub) :
    (g.comp f).image U = g.image (f.image U) := by
  ext
  simp [hx_mem]

theorem id_preimage (U : X.Sub) : (id X).preimage U = U := by ext; simp

theorem preimage_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) (W : Z.Sub) :
    (g.comp f).preimage W = f.preimage (g.preimage W) := by ext; simp

/-- On a graph the vertical summand in the first projection vanishes. -/
theorem dim_graph_inf_prod (U : X.Sub) (V : Y.Sub) :
    (f.graph ⊓ U.prod V).dim = (U ⊓ f.preimage V).dim := by
  have vertical : f.graph.vert = ⊥ :=
    bot_unique (leAt_top.mp (Sub.isGraph_iff.mp f.isGraph).2)
  simpa only [vertical, bot_inf_eq, Sub.dim_bot, zero_add, preimage] using
    f.graph.dim_inf_prod_fst U V

/-- The second projection loses precisely the kernel inside U. -/
theorem dim_graph_inf_prod_snd (U : X.Sub) (V : Y.Sub) :
    (f.graph ⊓ U.prod V).dim = (U ⊓ f.ker).dim + (f.image U ⊓ V).dim := by
  have kernel : f.graph.ker = f.ker := by
    ext x
    simp
  simpa only [kernel, image] using f.graph.dim_inf_prod_snd U V

theorem dim_splice (U : X.Sub) (V : Y.Sub) :
    (U ⊓ f.preimage V).dim + (f.image U ⊔ V).dim = U.dim + V.dim :=
  (f.graph.isGraph_iff_dim.mp f.isGraph) U V

/-- Rank-nullity on every subspace. -/
theorem dim_inf_ker_add_image (U : X.Sub) :
    (U ⊓ f.ker).dim + (f.image U).dim = U.dim := by
  simpa using f.dim_splice U ⊥

theorem dim_ker_add_range :
    f.ker.dim + f.range.dim = X.dim := by
  simpa using f.dim_inf_ker_add_image ⊤

theorem dim_image_le (U : X.Sub) : (f.image U).dim ≤ U.dim :=
  (le_add_of_nonneg_left (Sub.dim_nonneg _)).trans_eq (f.dim_inf_ker_add_image U)

/-- The quantitative image/preimage adjunction. -/
theorem leak_image (U : X.Sub) (V : Y.Sub) :
    (f.image U).leak V = U.leak (f.preimage V) := by
  exact sub_eq_zero.mp (vanish_top.mp ((f.graph.isGraph_iff_leak ⊤).mp f.isGraph U V))

theorem dim_graph : f.graph.dim = X.dim := by
  have full : (⊤ : X.Sub).prod (⊤ : Y.Sub) = ⊤ := by
    ext z
    simp
  simpa [full] using f.dim_graph_inf_prod ⊤ ⊤

theorem rank_le_left : f.rank ≤ X.dim := f.dim_image_le _
theorem rank_le_right : f.rank ≤ Y.dim := Sub.dim_le _
theorem rank_nonneg : 0 ≤ f.rank := Sub.dim_nonneg _

end Hom

namespace Descends
variable {f : kx.Arr X.wire Y.wire} (h : Descends X Y f)

theorem push_eq_image (U : X.Sub) : h.push U = h.hom.image U := by
  ext; simp [hx_mem,hom_apply]

theorem pull_eq_preimage (V : Y.Sub) : h.pull V = h.hom.preimage V := by
  ext; simp [hom_apply]

theorem zone_image (U : X.Sub) :
    (h.hom.image U).zone = U.zone.image f ⊔ Y.den := by rw [← push_eq_image]; rfl

theorem zone_preimage (V : Y.Sub) :
    (h.hom.preimage V).zone = X.num.whereIn f V.zone := by rw [← pull_eq_preimage]; rfl

theorem zone_inf_preimage (U : X.Sub) (V : Y.Sub) :
    (U ⊓ h.hom.preimage V).zone = U.zone.whereIn f V.zone := by
  rw [← h.pull_eq_preimage, h.zone_inf_pull]

theorem zone_image_sup (U : X.Sub) (V : Y.Sub) :
    (h.hom.image U ⊔ V).zone = U.zone.image f ⊔ V.zone := by
  rw [← h.push_eq_image, h.zone_push_sup]

end Descends

namespace Hom

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_image (f : ∀ i, X i ⟶ₕ Y i) (U : ∀ i, (X i).Sub)
    (y : ∀ i, (Y i).El s) (h : ∀ i, y i ∈ₕ (f i).image (U i))
    (hX : Legal X := by legal) (hY : Legal Y := by legal)
    (hf : Legal f := by legal) (hU : Legal U := by legal) (hy : Legal y := by legal) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, x i ∈ₕ U i ∧ f i (x i) = y i := by
  simpa using Sub.lift_dom (fun i => ((U i).prod ⊤ ⊓ (f i).graph).inv) y
    (by simpa [hx_mem] using h)

end Hom
end OAI.NumberTheory.RankCircuits.HX
