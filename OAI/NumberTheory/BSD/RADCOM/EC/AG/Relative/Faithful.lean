/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Family
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Frame
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Biprod
import OAI.NumberTheory.BSD.RADCOM.EC.AG.RelIso

/-!
# Full faithfulness

A natural transformation between families of vector bundle sections
comes from a unique bundle morphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R : Type} [CommRing A] [CommRing R]
variable {Y : Space A} {m n : Type}

namespace Mat

section

variable {K L : Type*} [CommRing K] [CommRing L] [Fintype m] [DecidableEq m]

/-- Standard basis column. -/
def vecOne (K : Type*) [CommRing K] (i : m) : Matrix m Unit K :=
  (1 : Matrix m m K).submatrix id fun _ => i

omit [Fintype m] in
lemma map_vecOne {F : Type*} [FunLike F K L] [RingHomClass F K L] (f : F) (i : m) :
    (vecOne K i).map f = vecOne L i :=
  congrArg (fun a => Matrix.submatrix a id (fun _ => i)) (Mat.map_one f)

lemma mul_vecOne (a : Matrix n m K) (i : m) (j : n) :
    (a * vecOne K i) j () = a j i :=
  Matrix.ext_iff.mpr (Matrix.mul_one a) j i

lemma ext_vecOne {a b : Matrix n m K} (h : ∀ i, a * vecOne K i = b * vecOne K i) : a = b :=
  Matrix.ext fun j i => by rw [← mul_vecOne a, ← mul_vecOne b, h]

omit [DecidableEq m] in
lemma ext_vec {a b : Matrix n m K} (h : ∀ x : Matrix m Unit K, a * x = b * x) : a = b := by
  classical
  exact ext_vecOne fun _ => h _

lemma sum_vecOne (x : Matrix m Unit K) : ∑ i, x i () • vecOne K i = x := by
  ext
  simp [Matrix.sum_apply, vecOne, Matrix.one_apply]

/-- Matrix by columns. -/
def ofCols (c : m → Matrix n Unit K) : Matrix n m K := Matrix.of fun j i => c i j ()

lemma ofCols_mul_vecOne (c : m → Matrix n Unit K) (i : m) :
    ofCols c * vecOne K i = c i :=
  Matrix.ext fun _ _ => mul_vecOne _ _ _

lemma ofCols_mul {f : K →+* L} (u : Matrix m Unit K →ₛₗ[f] Matrix n Unit L)
    (x : Matrix m Unit K) :
    ofCols (fun i => u (vecOne K i)) * x.map f = u x := by
  rw [← sum_vecOne (x.map f), Matrix.mul_sum]
  simp_rw [Matrix.map_apply, Matrix.mul_smul, ofCols_mul_vecOne, ← u.map_smulₛₗ]
  rw [← _root_.map_sum, sum_vecOne]

end
end Mat

def FiberPt.now [IsLocalRing R] (q : FiberPt Y R) : Y.Fn →+* R :=
  (Fn.eval (q.test (LR.self R))).toRingHom

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

namespace Bundle

open Mat

variable {V : Bundle Y m} {W : Bundle Y n} {a : Matrix n m Y.Fn}

/-- It suffices to preserve sections on each ring-valued fiber.
On the chart of a grid, test the columns of the canonical frame. -/
lemma mem_of_maps_fiber_sections
    (h : ∀ {R : Type} [CommRing R] (q : FiberPt Y R) (s : V.fam q),
      a.map q.ev * s.val ∈ (q.vb W).sects) :
    a ∈ V.hom W := by
  rw [mem_hom]
  rintro S @⟨ι, R, g, x⟩
  let c := Spec.chart x
  let e := piFrame R (V.pull c)
  have he : (V.pull c).Frame e := frame_piFrame R _
  have ha : a.map c.comap * e ∈ (free _ m).hom (W.pull c) := by
    apply mem_from_free_iff_col.mpr
    intro i
    rw [col_mul]
    -- The tautological point presents the chart over the product ring.
    let p : FiberPt (Spec A (∀ i, R i)) (∀ i, R i) := ⟨_, Spec.taut A _⟩
    apply (IsRelIso.taut A (∀ i, R i)).hom_iff.mp
    rw [Matrix.map_mul]
    exact h (.grid x) ⟨_, p.ev_mem (mem_from_free_iff_col.mp he.mem i)⟩
  have hc : a.map c.comap ∈ (V.pull c).hom (W.pull c) := by
    simpa only [Matrix.mul_assoc, he.mul_inv, Matrix.mul_one] using mul_mem ha he.inv_mem
  -- The projections recover the original tuple.
  let t : (Spec A (∀ i, R i)).Test S := ⟨g, Grid.proj R⟩
  have ht : t.post c = ⟨g, x⟩ :=
    congrArg (Test.mk g) (funext fun i => Y.map_proj R i x)
  have htgt : a.map (t.post c).tgt = (a.map c.comap).map t.tgt :=
    Matrix.ext fun i j => t.tgt_post c (a i j)
  rw [← ht, htgt]
  exact hc t

section

variable [IsLocalRing R]

/-- Coordinates on sections over a local fiber. -/
def coords (V : Bundle Y m) (q : FiberPt Y R) : V.fam q ≃ₗ[R] Matrix m Unit R :=
  .ofBijective _ ((q.vb V).Γeval_bijective (.pt R))

lemma coords_apply (q : FiberPt Y R) (s : V.fam q) :
    coords V q s = s.val.map (Fn.eval (show pt R (LR.self R) from ())) := rfl

lemma coords_map (q : FiberPt Y R) (ha : a ∈ V.hom W) (s : V.fam q) :
    coords W q ((famMap ha).app q s) =
      a.map q.now * coords V q s := by
  rw [coords_apply, famMap_val, Matrix.map_mul]
  rfl

end

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
lemma ext_fiber_local {b : Matrix n m Y.Fn}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (q : FiberPt Y R),
      a.map q.now = b.map q.now) :
    a = b := by
  apply Mat.fn_ext
  intro R x
  induction R, x using Space.induction_point with
  | step R φ x =>
    exact h R ⟨φ, x⟩

lemma famMap_inj (ha : a ∈ V.hom W) {b} (hb : b ∈ V.hom W)
    (h : famMap ha = famMap hb) : a = b := by
  apply ext_fiber_local
  intro R _ _ q
  refine ext_vec fun x => ?_
  obtain ⟨s, rfl⟩ := (coords V q).surjective x
  rw [← coords_map q ha, h, coords_map]

variable (u : V.fam.Hom W.fam)

section

variable [IsLocalRing R]

private def localMap (q : FiberPt Y R) : Matrix m Unit R →ₗ[R] Matrix n Unit R :=
  (coords W q).toLinearMap ∘ₗ u.app q ∘ₗ (coords V q).symm.toLinearMap

private def localMat (q : FiberPt Y R) : Matrix n m R := ofCols fun i => localMap u q (vecOne R i)

private lemma localMat_mul (q : FiberPt Y R) (s : V.fam q) :
    localMat u q * coords V q s = coords W q (u.app q s) := by
  calc
    _ = localMap u q (coords V q s) := ofCols_mul (localMap u q) (coords V q s)
    _ = _ := by
      change coords W q (u.app q ((coords V q).symm (coords V q s))) = _
      rw [LinearEquiv.symm_apply_apply]

end

private def mat : Matrix n m Y.Fn := Mat.fn fun x => localMat u (.of x)

private lemma now_mat [IsLocalRing R] (q : FiberPt Y R) :
    (mat u).map q.now = localMat u q :=
  congrArg (localMat (R := R) u) (FiberPt.of_value q)

private lemma ev_mat_mul (q : FiberPt Y R) (s : V.fam q) :
    (mat u).map q.ev * s.val = (u.app q s).val := by
  apply Mat.fn_ext
  intro S x
  induction S using LR.induction_self with
  | step S f =>
    rw [Matrix.map_mul]
    change (mat u).map (q.map f).now * coords V (q.map f) (V.fam.map q f s) =
      coords W (q.map f) (W.fam.map q f (u.app q s))
    rw [now_mat, localMat_mul, u.natural]

private lemma mat_mem : mat u ∈ V.hom W := by
  apply mem_of_maps_fiber_sections
  intro R _ q s
  rw [ev_mat_mul]
  exact (u.app q s).property

/-- Fullness. -/
lemma famMap_surj : ∃ a, ∃ ha : a ∈ V.hom W, famMap ha = u := by
  refine ⟨mat u, mat_mem u, LinFam.Hom.ext _ _ fun q s => ?_⟩
  exact Subtype.ext (ev_mat_mul u q s)

end Bundle

end OAI.NumberTheory.BSD.RADCOM.AG
