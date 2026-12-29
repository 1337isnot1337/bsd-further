/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Codiag

/-!
# kx.Wire maps into products
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

variable {I : NSA.Obj.{0}} {W Z : I → kx.Wire}

namespace Pin

@[simp] theorem eval_act_tuple [G.Small I] {f : ∀ i, kx.Arr A (W i)} {x : C.Pin s A} {i : I}
    (hW : Legal W := by legal) (hf : Legal f := by legal) :
    (C.act (Knobs.tuple f) x).eval i = C.act (f i) x := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_tuple hW hf]

@[simp] theorem eval_act_block [G.Small I] {f : ∀ i, kx.Arr (W i) (Z i)}
    {x : C.Pin s (Knobs.pi W)} {i : I}
    (hW : Legal W := by legal) (hZ : Legal Z := by legal) (hf : Legal f := by legal) :
    (C.act (Knobs.block f) x).eval i = C.act (f i) (x.eval i) := by
  rw [Knobs.block, eval_act_tuple hZ (by legal), act_comp, act_eval]

@[simp] theorem eval_act_single_self [G.Small I] {i : I} {x : C.Pin s (W i)} (hW : Legal W := by legal) :
    (C.act (Knobs.single W i) x).eval i = x := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_single_self hW, act_id]

@[simp] theorem eval_act_single_of_ne [G.Small I] {i j : I} {x : C.Pin s (W i)}
    (h : j ≠ i) (hW : Legal W := by legal) :
    (C.act (Knobs.single W i) x).eval j = 0 := by
  rw [eval, ← act_comp, Knobs.Coherent.eval_single_of_ne h hW, act_zero_map]

open IPred

/-- If two partial sums start together and have the same increments, their
difference acts as zero on any zone. Telescope the dimension of its image:
adding an index does not change the image, and the empty image is zero. -/
private theorem act_full_eq [G.Small I] (g h : IPred I → kx.Arr A B)
    (init : ∀ x : C.Pin ⊤ A, C.act (g emptyP) x = C.act (h emptyP) x)
    (step : ∀ p i, i ∉ p → ∀ x : C.Pin ⊤ A,
      C.act (g (plus i p)) x - C.act (h (plus i p)) x = C.act (g p) x - C.act (h p) x)
    {U : C.Zone A} {x : C.Pin s A} (hx : x ∈ₕ U)
    (hg : Legal g := by legal) (hh : Legal h := by legal) :
    C.act (g fullP) x = C.act (h fullP) x := by
  let Z (p) := U.image (g p - h p)
  have dec (p i) (hi : i ∉ p) : Z (plus i p) ≤ Z p := by
    refine Zone.image_le_iff.mpr fun y hy => ?_
    rw [act_sub_map, step p i hi, ← act_sub_map]
    exact Zone.act_mem_image _ hy
  have start : Z emptyP ≤ ⊥ :=
    Zone.image_le_iff.mpr fun y _ => by rw [Zone.mem_bot, act_sub_map, init, sub_self]
  have e : ⊥ = Z fullP := Zone.eq_of_le_of_dim_ge bot_le
    ((telescope_to fullP (fun p => (Z p).dim) fun p i hi => Zone.dim_mono (dec p i hi)).trans
      (Zone.dim_mono start))
  have hz : C.act (g fullP - h fullP) x ∈ₕ Z fullP := Zone.act_mem_image _ hx
  rwa [← e, Zone.mem_bot, act_sub_map, sub_eq_zero] at hz

theorem act_codiag_single [G.Small I] (i : I) {U : C.Zone A} {x : C.Pin s A} (hx : x ∈ₕ U) :
    C.act (Knobs.codiag I A) (C.act (Knobs.single (fun _ => A) i) x) = x := by
  classical
  have e := act_full_eq
    (fun p => (Knobs.subtotal A p).comp (Knobs.single (fun _ => A) i))
    (fun p => if i ∈ p then Knobs.id A else 0) (by intro y; simp) (by
      intro p j hj y
      rw [Knobs.Coherent.subtotal_plus A hj]
      by_cases h : j = i
      · subst j
        simp (disch := licit) [hj]
      · simp (disch := licit) [Ne.symm h]
        exact eval_act_single_of_ne h) hx
  simpa [Knobs.codiag] using e

variable [s.q.Small I]

theorem act_sum {f : kx.Arr A B} {x : I → C.Pin s A} {U : C.Zone A}
    (k : ∀ i, x i ∈ₕ U) (hx : Legal x := by legal) :
    C.act f (∑ₚ i, x i) = ∑ₚ i, C.act f (x i) := by
  have := s.small I
  let b := Knobs.block (W := fun _ : I => A) (Z := fun _ => B) (fun _ => f)
  have m : pi x ∈ₕ Zone.pi (fun _ => U) := by simpa (disch := licit) using k
  have e := act_full_eq (fun p => f.comp (Knobs.subtotal A p))
    (fun p => (Knobs.subtotal B p).comp b) (by intro y; simp) (by
      intro p i hi y
      simp (disch := licit) [Knobs.Coherent.subtotal_plus _ hi, b]) m
  have eb : C.act b (pi x) = pi (fun i => C.act f (x i)) :=
    pi_ext (by simp (disch := licit) [b])
  simpa only [sum, Knobs.codiag, act_comp, eb] using e

end Pin
end OAI.NumberTheory.RankCircuits.HX
