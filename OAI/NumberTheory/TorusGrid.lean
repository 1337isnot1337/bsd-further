/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Torsion coordinates on products of unit circles

Division by a nonzero natural number identifies residues with torsion on the
unit circle. The identification works coordinatewise for any index type.
Only the count of points needs a finite index type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.TorusGrid

/-- The subgroup killed by multiplication by `n`. -/
abbrev K (G : Type*) [AddCommGroup G] (n : ℕ) :=
  (nsmulAddMonoidHom n : G →+ G).ker

/-- Every multiple of an annihilator also kills the element. -/
theorem enlarge {G : Type*} [AddCommMonoid G] {a b : ℕ} (h : a ∣ b)
    {x : G} (hx : a • x = 0) : b • x = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm, mul_smul, hx, smul_zero]

/-- An embedding induces an equivalence on torsion if its range contains
the target torsion. Injectivity reflects the equation `n • x = 0`. -/
def restrict {G H : Type*} [AddCommGroup G] [AddCommGroup H] (n : ℕ)
    (f : G →+ H) (hf : Function.Injective f) (hit : K H n ≤ f.range) :
    K G n ≃+ K H n := by
  let g : K G n →+ K H n :=
    (f.domRestrict (K G n)).codRestrict (K H n) fun x => by
      change n • f x.val = 0
      rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]
  apply AddEquiv.ofBijective g
  constructor
  · intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hit hy
    have hx : n • x = 0 := by
      apply hf
      rw [map_nsmul, map_zero]
      exact hy
    exact ⟨⟨x, hx⟩, rfl⟩

/-- Every point killed by `n` has a unique residue representing it as `j / n`. -/
theorem scalar {n : ℕ} [NeZero n] (x : UnitAddCircle) :
    n • x = 0 ↔ ∃! y : ZMod n, ZMod.toAddCircle y = x := by
  constructor
  · intro hx
    obtain ⟨j, _, hj⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp hx
    have h : ZMod.toAddCircle (j : ZMod n) = x := by
      rw [ZMod.toAddCircle_natCast]
      simpa only [mul_one] using hj
    exact ⟨j, h, fun y hy => ZMod.toAddCircle_injective n (hy.trans h.symm)⟩
  · rintro ⟨y, rfl, _⟩
    rw [← map_nsmul]
    simp [nsmul_eq_mul]

/-- Divide each residue by `n` modulo one. -/
def coords (ι : Type*) (n : ℕ) [NeZero n] :
    (ι → ZMod n) ≃+ K (ι → UnitAddCircle) n := by
  let f : (ι → ZMod n) →+ (ι → UnitAddCircle) :=
    AddMonoidHom.mk' (fun y i => ZMod.toAddCircle (y i))
      (fun x y => funext fun i => map_add ZMod.toAddCircle (x i) (y i))
  have killed (y : ι → ZMod n) : n • f y = 0 := by
    rw [← map_nsmul]
    have hy : n • y = 0 := by
      funext i
      simp [nsmul_eq_mul]
    rw [hy, map_zero]
  apply AddEquiv.ofBijective (f.codRestrict (K _ n) killed)
  constructor
  · intro x y h
    funext i
    exact ZMod.toAddCircle_injective n (congrFun (congrArg Subtype.val h) i)
  · rintro ⟨x, hx⟩
    change n • x = 0 at hx
    choose y hy using fun i => ((scalar (n := n) (x i)).mp (congrFun hx i)).exists
    exact ⟨y, Subtype.ext (funext hy)⟩

theorem coords_apply {ι : Type*} {n : ℕ} [NeZero n] (y : ι → ZMod n) (i : ι) :
    (coords ι n y).val i = ZMod.toAddCircle (y i) := rfl

theorem card (ι : Type*) [Finite ι] (n : ℕ) [NeZero n] :
    Nat.card (K (ι → UnitAddCircle) n) = n ^ Nat.card ι := by
  rw [← Nat.card_congr (coords ι n).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card]

/-- Read the two entries of a vector as an ordered pair. -/
def two (G : Type*) [AddCommGroup G] : (Fin 2 → G) ≃+ G × G where
  toEquiv := finTwoArrowEquiv G
  map_add' _ _ := rfl

/-- The same coordinates for a torus written as a binary product. -/
def prodCoords (n : ℕ) [NeZero n] :
    ZMod n × ZMod n ≃+ K (UnitAddCircle × UnitAddCircle) n := by
  let e := two UnitAddCircle
  have hit : K (UnitAddCircle × UnitAddCircle) n ≤ e.toAddMonoidHom.range :=
    fun y _ => e.surjective y
  exact ((two (ZMod n)).symm.trans (coords (Fin 2) n)).trans
    (restrict n e.toAddMonoidHom e.injective hit)

theorem prodCoords_apply {n : ℕ} [NeZero n] (y : ZMod n × ZMod n) :
    (prodCoords n y).val = (ZMod.toAddCircle y.1, ZMod.toAddCircle y.2) := rfl

end OAI.NumberTheory.TorusGrid
