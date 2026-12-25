/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Prism
public import OAI.NumberTheory.HeckeWeil.AR.Reval
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.G.Optics

open AR Web

variable {F : Frame} {W : Web F} [Lat W] {A B : F}

/-- Extend along a dense range. -/
lemma extend {ι X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {j : ι → X} (hj : DenseRange j) (f : ι → Y) (K : NNReal)
    (h : ∀ a b, dist (f a) (f b) ≤ K * dist (j a) (j b)) :
    ∃ g : C(X, Y), LipschitzWith K g ∧ ∀ a, g (j a) = f a := by
  choose s t using fun a : Set.range j => a.property
  have e : LipschitzWith K (f ∘ s) := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [t, Subtype.dist_eq] using h (s a) (s b)
  have l := Dense.lipschitzWith_extend hj e
  refine ⟨⟨_, l.continuous⟩, l, fun a => ?_⟩
  let x : Set.range j := ⟨j a, a, rfl⟩
  refine (Dense.extend_eq hj e.continuous x).trans ?_
  exact dist_le_zero.mp ((h (s x) a).trans_eq (by rw [t]; simp [x]))

/-- Test a continuous identity on a dense range. For several inputs
use the product of the dense ranges, one for each input. -/
private lemma dense_eq {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    {j : ι → X} (d : DenseRange j) {f g : X → Z}
    (h : ∀ i, f (j i) = g (j i))
    (hf : Continuous f := by fun_prop) (hg : Continuous g := by fun_prop) :
    ∀ x, f x = g x :=
  congrFun (d.equalizer hf hg (funext h))

variable (p : prism W)

/-- Valuation from prism point. -/
def tone (A : F) : Val (Bnd (W A)) where
  eval := p.val A
  mono := (node p).mono A
  add := (node p).modular

variable [RevalAPI.{1}]

/-- Metric revaluation for the node. -/
def kit (A : F) : RevalKit (tone p A) :=
  (reval_bnd _ ((node p).zero A) 1 (node p).shift).some

/-- Revalued space. -/
abbrev Y (A : F) := (kit p A).Y

/-- Read bounded point in revalued space. -/
def read : Bnd (W A) → Y p A := (kit p A).map

lemma read0 : read p (0 : Bnd (W A)) = 0 := (kit p A).zero

lemma readLen (x : Bnd (W A)) : len (read p x) = p.val A x := (kit p A).len ..

lemma readShift (x : Bnd (W A)) (t : ℝ) :
    read p (shift x t) = shift (read p x) t := (kit p A).shift ..

lemma readInf (x y : Bnd (W A)) : read p (x ⊓ y) = read p x ⊓ read p y :=
  (kit p A).inf ..

lemma readSup (x y : Bnd (W A)) : read p (x ⊔ y) = read p x ⊔ read p y :=
  (kit p A).sup ..

lemma readMono : Monotone (read p (A := A)) := by
  intro _ _ h
  rw [← inf_eq_left, ← readInf, inf_eq_left.mpr h]

lemma dense : DenseRange (read p (A := A)) := (kit p A).dense

lemma readRate (A : F) : rate (Y p A) = 1 := by
  have h := readLen p (anchor 1 (X := Bnd (W A)))
  rw [(node p).anchor, anchor, readShift, read0, len_shift] at h
  simpa using h

lemma readCall (x y : Bnd (W A)) (t : ℝ) :
    call (read p x) (read p y) t = p.val A y - p.val A (y ⊓ shift x t) := by
  rw [call, gap, ← readShift, ← readInf, readLen, readLen]

variable [DisplAPI.{1}]

lemma readIsometry (f : Bnd (W A) → Bnd (W B)) (c : ℝ)
    (i : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (s : ∀ x t, f (shift x t) = shift (f x) t)
    (l : ∀ x, p.val _ (f x) = p.val _ x + c) (x y) :
    dist (read p (f x)) (read p (f y)) = dist (read p x) (read p y) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← area_bt, ← area_bt]
  simp only [area, readCall, ← s, ← i, l, add_sub_add_right_eq_sub]

lemma actIsom (g : A ⟶ᵍ B) (x y : Bnd (W A)) :
    dist (read p (cappedAct g x)) (read p (cappedAct g y)) =
      dist (read p x) (read p y) :=
  readIsometry p _ 0 (fun a b => Region.ext (Lat.act_inf g a.val b.val))
    (fun a t => Region.ext (Lat.act_shift g a.val t))
    (by simp [(node p).act]) x y

lemma tenIsom (x y : Bnd (W A)) (z : Bnd (W B)) :
    dist (read p (cappedTen x z)) (read p (cappedTen y z)) =
      dist (read p x) (read p y) :=
  readIsometry p (cappedTen · z) _
    (fun a b => Region.ext (Lat.inf_ten a.val b.val z.val))
    (fun a t => Region.ext (Lat.shift_ten a.val t z.val))
    (fun _ => (node p).ten ..) x y

lemma tenIsom' (x : Bnd (W A)) (y z : Bnd (W B)) :
    dist (read p (cappedTen x y)) (read p (cappedTen x z)) =
      dist (read p y) (read p z) :=
  readIsometry p (cappedTen x) _
    (fun a b => Region.ext (ten_inf x.val a.val b.val))
    (fun a t => Region.ext (ten_shift x.val a.val t))
    (fun _ => ((node p).ten ..).trans (add_comm ..)) y z

lemma existsAct (g : A ⟶ᵍ B) :
    ∃ f : C(Y p A, Y p B), ∀ x, f (read p x) = read p (cappedAct g x) := by
  obtain ⟨f, _, e⟩ := extend (dense p) (fun x => read p (cappedAct g x)) 1 (by simp [actIsom])
  exact ⟨f, e⟩

/-- Extended gate action on revalued spaces. -/
def rotate (g : A ⟶ᵍ B) := (existsAct p g).choose

lemma rotate_apply (g : A ⟶ᵍ B) (x) :
    rotate p g (read p x) = read p (cappedAct g x) :=
  (existsAct p g).choose_spec ..

lemma existsTen (A B : F) :
    ∃ f : C(Y p A × Y p B, Y p (A ▣ B)), ∀ x y,
      f (read p x, read p y) = read p (cappedTen x y) := by
  obtain ⟨f, _, e⟩ := extend ((dense p).prodMap (dense p))
    (fun z : Bnd (W A) × Bnd (W B) => read p (cappedTen z.1 z.2)) 2 (by
      rintro ⟨x, y⟩ ⟨u, v⟩
      simp only [Prod.map_apply, Prod.dist_eq, NNReal.coe_ofNat, two_mul]
      apply (dist_triangle _ (read p (cappedTen u y)) _).trans
      rw [tenIsom, tenIsom']
      exact add_le_add (le_max_left ..) (le_max_right ..))
  exact ⟨f, fun x y => e (x, y)⟩

/-- Extended tensor on revalued spaces. -/
def merge := (existsTen p A B).choose

@[fun_prop] theorem continuous_merge : Continuous (merge p : Y p A × Y p B → Y p (A ▣ B)) :=
  (merge p).continuous

lemma merge_apply (x : Bnd (W A)) (y : Bnd (W B)) :
    merge p (read p x, read p y) = read p (cappedTen x y) :=
  (existsTen p A B).choose_spec ..

omit [DisplAPI.{1}] in
lemma read_congr {x y : Bnd (W A)} (h : x.val = y.val) : read p x = read p y :=
  congrArg _ (Region.ext h)

/-- Revalued web. All equations checked on the dense subspace. -/
def web : Web F where
  Pt := Y p
  act g x := rotate p g x
  ten x y := merge p (x, y)
  act_id {A} := by
    refine dense_eq (dense p) fun x => ?_
    rw [rotate_apply]
    exact read_congr p (W.act_id x.val)
  act_seq g h := by
    refine dense_eq (dense p) fun x => ?_
    simp only [rotate_apply]
    exact read_congr p (W.act_seq g h x.val)
  act_par g h := by
    rw [← Prod.forall']
    refine dense_eq ((dense p).prodMap (dense p)) fun ⟨x, y⟩ => ?_
    simp only [Prod.map_apply, merge_apply, rotate_apply]
    exact read_congr p (W.act_par g h x.val y.val)
  act_swap {A B} := by
    rw [← Prod.forall']
    refine dense_eq ((dense p).prodMap (dense p)) fun ⟨x, y⟩ => ?_
    simp only [Prod.map_apply, merge_apply, rotate_apply]
    exact read_congr p (W.act_swap x.val y.val)
  act_assoc {A B C} := by
    rw [← Prod.forall', ← Prod.forall']
    refine dense_eq (((dense p).prodMap (dense p)).prodMap (dense p)) fun ⟨⟨x, y⟩, z⟩ => ?_
    simp only [Prod.map_apply, merge_apply, rotate_apply]
    exact read_congr p (W.act_assoc x.val y.val z.val)
  act_unitor {A} := by
    refine dense_eq (dense p) fun x => ?_
    rw [← read0 p, merge_apply, rotate_apply]
    exact read_congr p (W.act_unitor x.val)
  act_zero g := by
    rw [← read0 p, rotate_apply, ← read0 p]
    exact read_congr p (W.act_zero g)
  dist_act g := by
    rw [← Prod.forall']
    refine dense_eq ((dense p).prodMap (dense p)) fun ⟨x, y⟩ => ?_
    simp only [Prod.map_apply, rotate_apply, actIsom]
  ten_zero A B := by
    rw [← read0 p, ← read0 p, merge_apply, ← read0 p]
    exact read_congr p (W.ten_zero A B)
  dist_ten_r {A B} := by
    rw [← Prod.forall', ← Prod.forall']
    refine dense_eq (((dense p).prodMap (dense p)).prodMap (dense p)) fun ⟨⟨x, y⟩, z⟩ => ?_
    simp only [Prod.map_apply, merge_apply, tenIsom]

instance : CompleteCat (web p) where
  comparison A := Cat.comparison (X := Y p A)
  complete A := Cat.complete (X := Y p A)

instance : LatData (web p) where
  kit A := LatKit.of (Y p A)

/-- Interpretation with web-valued type. -/
def see : Bnd (W A) → web p A := read p

lemma seeZero : see p (0 : Bnd (W A)) = 0 := read0 p

lemma seeLen (x : Bnd (W A)) : len (see p x) = p.val A x := readLen p x

lemma seeShift (x : Bnd (W A)) (t : ℝ) :
    see p (shift x t) = shift (see p x) t := readShift ..

lemma seeInf (x y : Bnd (W A)) : see p (x ⊓ y) = see p x ⊓ see p y := readInf ..

lemma seeSup (x y : Bnd (W A)) : see p (x ⊔ y) = see p x ⊔ see p y := readSup ..

lemma seeMono : Monotone (see p (A := A)) := readMono ..

lemma seeAct (g : A ⟶ᵍ B) (x) : see p (cappedAct g x) = g ▷ᵍ see p x :=
  (rotate_apply ..).symm

lemma seeTen (x : Bnd (W A)) (y : Bnd (W B)) :
    see p (cappedTen x y) = see p x ⊗ᵍ see p y :=
  (merge_apply ..).symm

lemma seeDense : DenseRange (see p (A := A)) := dense p

lemma seeCongr {x y : Bnd (W A)} (h : x.val = y.val) : see p x = see p y :=
  congrArg _ (Region.ext h)

instance : Lat (web p) where
  rate_one A := readRate p A
  act_inf g := by
    rw [← Prod.forall']
    refine dense_eq ((seeDense p).prodMap (seeDense p)) fun ⟨x, y⟩ => ?_
    simp only [Prod.map_apply, ← seeInf, ← seeAct]
    exact seeCongr p (Lat.act_inf g x.val y.val)
  act_shift g x t := by
    revert x
    refine dense_eq (seeDense p) fun x => ?_
    simp only [← seeShift, ← seeAct]
    exact seeCongr p (Lat.act_shift g x.val t)
  inf_ten {A B} := by
    rw [← Prod.forall', ← Prod.forall']
    refine dense_eq (((seeDense p).prodMap (seeDense p)).prodMap (seeDense p)) fun ⟨⟨x, y⟩, z⟩ => ?_
    simp only [Prod.map_apply, ← seeInf, ← seeTen]
    exact seeCongr p (Lat.inf_ten x.val y.val z.val)
  shift_ten x t y := by
    revert x y
    rw [← Prod.forall']
    refine dense_eq ((seeDense p).prodMap (seeDense p)) fun ⟨x, y⟩ => ?_
    simp only [Prod.map_apply, ← seeShift, ← seeTen]
    exact seeCongr p (Lat.shift_ten x.val t y.val)

instance : AllTight (web p) where
  tight {A} x := bt_tight (X := Y p A) x

end OAI.NumberTheory.HeckeWeil.G.Optics
