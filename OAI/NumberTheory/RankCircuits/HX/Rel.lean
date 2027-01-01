/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Prod

/-!
# Additive relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

namespace Obj.Sub

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

@[legal_def 3] def dom (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.fst X Y).push R

@[legal_def 3] def range (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.snd X Y).push R

@[legal_def 3] def inv (R : (X ×ₕ Y).Sub) : (Y ×ₕ X).Sub :=
  ((Descends.snd Y X).pair (Descends.fst Y X)).pull R

/-- Hit Y from 0. -/
def vert (R : (X ×ₕ Y).Sub) : Y.Sub := (Descends.inr X Y).pull R

/-- Reach zero. -/
def ker (R : (X ×ₕ Y).Sub) : X.Sub := (Descends.inl X Y).pull R

@[legal_def 3] def relImage (R : (X ×ₕ Y).Sub) (U : X.Sub) : Y.Sub :=
  (R ⊓ U.prod ⊤).range

@[legal_def 3] def relPreimage (R : (X ×ₕ Y).Sub) (V : Y.Sub) : X.Sub :=
  (R ⊓ (⊤ : X.Sub).prod V).dom

open Descends in
@[legal_def 3] def after (S : (Y ×ₕ Z).Sub) (R : (X ×ₕ Y).Sub) : (X ×ₕ Z).Sub :=
  ((fst X _).pair ((snd Y Z).comp (snd ..))).push
    (((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
      (snd ..).pull S)

open Descends in
@[legal_def 3] def pair (R : (X ×ₕ Y).Sub) (S : (X ×ₕ Z).Sub) : (X ×ₕ Y ×ₕ Z).Sub :=
  ((fst X _).pair ((fst Y Z).comp (snd ..))).pull R ⊓
    ((fst X _).pair ((snd Y Z).comp (snd ..))).pull S

variable {R : (X ×ₕ Y).Sub} {x : X.El s} {y : Y.El s}

@[hx_mem] theorem mem_dom : x ∈ₕ R.dom ↔ ∃ y, x.pair y ∈ₕ R := by
  simp [dom,hx_mem,El.exists_pair]

@[hx_mem] theorem mem_range : y ∈ₕ R.range ↔ ∃ x, El.pair x y ∈ₕ R := by
  simp [range,hx_mem,El.exists_pair]

@[simp] theorem mem_vert : y ∈ₕ R.vert ↔ El.pair 0 y ∈ₕ R := by simp [vert]
@[simp] theorem mem_ker : x ∈ₕ R.ker ↔ x.pair 0 ∈ₕ R := by simp [ker]

@[simp] theorem mem_inv {z : (Y ×ₕ X).El s} :
    z ∈ₕ R.inv ↔ z.snd.pair z.fst ∈ₕ R := by
  rw [inv, Descends.mem_pull, Descends.pair_act]
  rfl

@[hx_mem] theorem mem_relImage {U : X.Sub} :
    y ∈ₕ R.relImage U ↔ ∃ x ∈ₕ U, x.pair y ∈ₕ R := by
  simp [relImage,hx_mem,and_comm]

@[hx_mem] theorem mem_relPreimage {V : Y.Sub} :
    x ∈ₕ R.relPreimage V ↔ ∃ y ∈ₕ V, x.pair y ∈ₕ R := by
  simp [relPreimage,hx_mem,and_comm]

theorem relImage_mono (R : (X ×ₕ Y).Sub) : Monotone R.relImage := by
  intro U U' h s y hy
  obtain ⟨x, hx, hxy⟩ := mem_relImage.mp hy
  exact mem_relImage.mpr ⟨x, h hx, hxy⟩

theorem relPreimage_mono (R : (X ×ₕ Y).Sub) : Monotone R.relPreimage := by
  intro V V' h s x hx
  obtain ⟨y, hy, hxy⟩ := mem_relPreimage.mp hx
  exact mem_relPreimage.mpr ⟨y, h hy, hxy⟩

open Descends in
private theorem act12 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((fst Y Z).comp (snd ..))).act z = z.fst.pair z.snd.fst := by
  rw [pair_act (fst ..) ((fst Y Z).comp (snd ..)), comp_act (fst Y Z) (snd ..)]; rfl

open Descends in
private theorem act13 (z : (X ×ₕ Y ×ₕ Z).El s) :
    ((fst X _).pair ((snd Y Z).comp (snd ..))).act z = z.fst.pair z.snd.snd := by
  rw [pair_act (fst ..) ((snd Y Z).comp (snd ..)), comp_act (snd Y Z) (snd ..)]; rfl

@[hx_mem] theorem mem_after {S : (Y ×ₕ Z).Sub} {z : (X ×ₕ Z).El s} :
    z ∈ₕ S.after R ↔ ∃ y, z.fst.pair y ∈ₕ R ∧ El.pair y z.snd ∈ₕ S := by
  rw [after, Descends.mem_push]
  simp [act12, act13, El.exists_pair, El.ext_iff]

@[simp] theorem mem_pair {S : (X ×ₕ Z).Sub} {z : (X ×ₕ Y ×ₕ Z).El s} :
    z ∈ₕ R.pair S ↔ z.fst.pair z.snd.fst ∈ₕ R ∧ z.fst.pair z.snd.snd ∈ₕ S := by
  simp [pair, act12, act13]

theorem dim_vert_add_dom (R : (X ×ₕ Y).Sub) :
    R.vert.dim + R.dom.dim = R.dim := by
  have k : R ⊓ (Descends.fst X Y).pull ⊥ = (⊥ : X.Sub).prod R.vert := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : x = 0 <;> simp [h]
  simpa [k,dom] using (Descends.fst X Y).dim R

theorem dim_ker_add_range (R : (X ×ₕ Y).Sub) :
    R.ker.dim + R.range.dim = R.dim := by
  have k : R ⊓ (Descends.snd X Y).pull ⊥ = R.ker.prod ⊥ := by
    apply ext
    rw [El.forall_pair]
    intro x y
    by_cases h : y = 0 <;> simp [h]
  simpa [k,range] using (Descends.snd X Y).dim R

/-- Project the restricted relation onto the first coordinate. -/
theorem dim_inf_prod_fst (R : (X ×ₕ Y).Sub) (U : X.Sub) (V : Y.Sub) :
    (R ⊓ U.prod V).dim = (R.vert ⊓ V).dim + (U ⊓ R.relPreimage V).dim := by
  have vertical : (R ⊓ U.prod V).vert = R.vert ⊓ V := by
    ext y
    simp
  have domain : (R ⊓ U.prod V).dom = U ⊓ R.relPreimage V := by
    ext x
    simp only [mem_dom, mem_inf, mem_prod, El.fst_pair, El.snd_pair, mem_relPreimage]
    constructor
    · rintro ⟨y, hxy, hx, hy⟩
      exact ⟨hx, y, hy, hxy⟩
    · rintro ⟨hx, y, hy, hxy⟩
      exact ⟨y, hxy, hx, hy⟩
  rw [← dim_vert_add_dom, vertical, domain]

/-- Project the same restriction onto the second coordinate. -/
theorem dim_inf_prod_snd (R : (X ×ₕ Y).Sub) (U : X.Sub) (V : Y.Sub) :
    (R ⊓ U.prod V).dim = (U ⊓ R.ker).dim + (R.relImage U ⊓ V).dim := by
  have kernel : (R ⊓ U.prod V).ker = U ⊓ R.ker := by
    ext x
    simp [and_comm]
  have image : (R ⊓ U.prod V).range = R.relImage U ⊓ V := by
    ext y
    simp only [mem_range, mem_inf, mem_prod, El.fst_pair, El.snd_pair, mem_relImage]
    constructor
    · rintro ⟨x, hxy, hx, hy⟩
      exact ⟨⟨x, hx, hxy⟩, hy⟩
    · rintro ⟨⟨x, hx, hxy⟩, hy⟩
      exact ⟨x, hxy, hx, hy⟩
  rw [← dim_ker_add_range, kernel, image]

/-- The image counts the part of U in the domain, less the kernel, plus the vertical space. -/
theorem dim_relImage (R : (X ×ₕ Y).Sub) (U : X.Sub) :
    (R.relImage U).dim = R.vert.dim + (U ⊓ R.dom).dim - (U ⊓ R.ker).dim := by
  have full : R.relPreimage ⊤ = R.dom := by
    ext x
    simp [mem_relPreimage, mem_dom]
  have projections := (R.dim_inf_prod_fst U ⊤).symm.trans (R.dim_inf_prod_snd U ⊤)
  rw [full, inf_top_eq, inf_top_eq] at projections
  exact eq_sub_of_add_eq' projections.symm

/-- Restricting the target from top to V leaves the second projection kernel
unchanged. Cancelling it gives conservation on the domain and above the vertical space. -/
theorem dim_rel_splice (R : (X ×ₕ Y).Sub) (U : X.Sub) (V : Y.Sub) :
    (U ⊓ R.relPreimage V).dim + (R.relImage U ⊔ V).dim =
      (U ⊓ R.dom).dim + (R.vert ⊔ V).dim := by
  have projections := (R.dim_inf_prod_fst U V).symm.trans (R.dim_inf_prod_snd U V)
  linarith only [projections, R.dim_relImage U, dim_inf_add_sup (R.relImage U) V,
    dim_inf_add_sup R.vert V]

/-- The failure of the quantitative adjunction is the vertical leak minus the domain leak. -/
theorem leak_relImage_eq (R : (X ×ₕ Y).Sub) (U : X.Sub) (V : Y.Sub) :
    (R.relImage U).leak V - U.leak (R.relPreimage V) =
      R.vert.leak V - U.leak R.dom := by
  rw [leak_eq, leak_eq R.vert, leak, leak]
  linarith only [R.dim_rel_splice U V]

/-- No need to saturate the wire domain by the denominator. -/
theorem zone_dom (R : (X ×ₕ Y).Sub) :
    R.dom.zone = R.zone.image (Knobs.fst ..) := by
  change R.zone.image _ ⊔ X.den = _
  apply sup_eq_left.mpr
  intro s x hx
  apply Zone.mem_image.mpr
  exact ⟨x.pair 0, R.lo (by simpa [Obj.prod]), by simp⟩

end Obj.Sub
variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}

theorem Zone.lift_image {I : NSA.Obj} [Testable I] {A B : I → kx.Wire}
    (U : ∀ i, C.Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)) (y : ∀ i, C.Pin s (B i))
    (h : ∀ i, y i ∈ₕ (U i).image (f i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hU : Legal U := by legal) (hf : Legal f := by legal) (hy : Legal y := by legal) :
    ∃ x : ∀ i, C.Pin s (A i), Legal x ∧ ∀ i, x i ∈ₕ U i ∧ C.act (f i) (x i) = y i := by
  obtain ⟨J,r,t,e⟩ := Testable.exists_retract (A := I)
  obtain ⟨x,hx,g⟩ := C.lift_image
    (A := fun j => A (r j)) (B := fun j => B (r j))
    (U := fun j => U (r j)) (f := fun j => f (r j)) (y := fun j => y (r j))
    (by legal) (by legal) (by legal) (by legal) (by legal) (fun _ => h _)
  let P (k : I → I) := ∃ x : ∀ i, C.Pin s (A (k i)), Legal x ∧
    ∀ i, x i ∈ₕ U (k i) ∧ C.act (f (k i)) (x i) = y (k i)
  have hp : P (fun i => r (t i)) := ⟨fun i => x (t i), by legal,fun i => g _⟩
  rw [funext e] at hp
  exact hp

namespace Obj

variable {I : NSA.Obj} [Testable I] {X Y : I → C.Obj}

theorem lift_view {x : ∀ i, (X i).El s} (hx : Legal x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Legal p ∧
      ∃ h : ∀ i, p i ∈ₕ (X i).num, x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,g⟩ :=
    (legal_family_present_iff (fun i p x => ∃ h, x = (X i).view p h) x).mp hx
  choose h hh using g
  exact ⟨p,hp,h,funext hh⟩

/-- Legal lift: if one can complete `x` to satisfy the relation, one
can do so legally. -/
theorem Sub.lift_dom (R : ∀ i, (X i ×ₕ Y i).Sub) (x : ∀ i, (X i).El s)
    (h : ∀ i, x i ∈ₕ (R i).dom)
    (hX : Legal X := by legal) (hY : Legal Y := by legal)
    (hR : Legal R := by legal) (hx : Legal x := by legal) :
    ∃ y : ∀ i, (Y i).El s, Legal y ∧ ∀ i, (x i).pair (y i) ∈ₕ R i := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  obtain ⟨z,hz,g⟩ := Zone.lift_image (fun i => (R i).zone)
    (fun i => Knobs.fst ..) p (by simpa [Sub.zone_dom] using h)
  let w (i : I) := (X i ×ₕ Y i).view (z i) ((R i).hi (g i).1)
  refine ⟨fun i => (w i).snd, by unfold w; legal, fun i => ?_⟩
  have e : (w i).fst = (X i).view (p i) (k i) := by
    unfold w
    rw [El.view_fst, view_eq, ← act_fst,(g i).2]
    simp
  dsimp only
  rw [← e, El.eta]
  exact Sub.view_mem.mpr (g i).1

end Obj
end OAI.NumberTheory.RankCircuits.HX
