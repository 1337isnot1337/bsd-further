/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Place

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open scoped TensorProduct NumberField
open Module

abbrev Over (K R : Type*) [Field K] [CommRing R] := R ⊗[ℤ] 𝓞 K

namespace Over

variable {K R S T ι : Type*} [Field K] [CommRing R] [CommRing S] [CommRing T]

variable (K) in
@[expose]
def ofL : R →+* Over K R := algebraMap R (Over K R)

variable (R) in
def ofR : 𝓞 K →+* Over K R := Algebra.TensorProduct.includeRight.toRingHom

def lift (f : R →+* S) (g : 𝓞 K →+* S) : Over K R →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ => Commute.all _ _).toRingHom

lemma ofL_apply (x : R) : ofL K x = x ⊗ₜ 1 := by rfl
lemma ofR_apply (x : 𝓞 K) : ofR R x = 1 ⊗ₜ x := by rfl

@[simp] lemma lift_tmul (f : R →+* S) (g : 𝓞 K →+* S) (x y) :
    lift f g (x ⊗ₜ y) = f x * g y := by simp [lift]

@[simp] lemma lift_ofL (f : R →+* S) (g : 𝓞 K →+* S) (x) :
    lift f g (ofL K x) = f x := by simp [ofL_apply]

@[simp] lemma lift_ofR (f : R →+* S) (g : 𝓞 K →+* S) (y) :
    lift f g (ofR R y) = g y := by simp [ofR_apply]

lemma ofL_mul_ofR (x : R) (y : 𝓞 K) : ofL K x * ofR R y = x ⊗ₜ y := by
  simp [ofL_apply,ofR_apply]

def map (f : R →+* S) : Over K R →+* Over K S :=
  (Algebra.TensorProduct.map f.toIntAlgHom (AlgHom.id ℤ (𝓞 K))).toRingHom

@[simp] lemma map_tmul (f : R →+* S) (x : R) (y : 𝓞 K) :
    map f (x ⊗ₜ y) = f x ⊗ₜ y := by rfl

@[simp] lemma map_ofL (f : R →+* S) (x : R) : map f (ofL K x) = ofL K (f x) := by rfl

@[simp] lemma map_ofR (f : R →+* S) (y : 𝓞 K) : map f (ofR R y) = ofR S y := by
  rw [ofR_apply, map_tmul, map_one, ofR_apply]

lemma map_map (f : R →+* S) (g : S →+* T) (x : Over K R) :
    map g (map f x) = map (g.comp f) x :=
  (LinearMap.rTensor_comp_apply (𝓞 K) g.toIntAlgHom.toLinearMap f.toIntAlgHom.toLinearMap x).symm

@[simp] lemma map_id (x : Over K R) : map (RingHom.id _) x = x :=
  LinearMap.rTensor_id_apply (𝓞 K) R x

/-- ℤ-linear base change -/
def lmap (f : R →+ S) : Over K R →+ Over K S :=
  (f.toIntLinearMap.rTensor (𝓞 K)).toAddMonoidHom

@[simp] lemma lmap_tmul (f : R →+ S) (x : R) (y : 𝓞 K) :
    lmap f (x ⊗ₜ y) = f x ⊗ₜ y := by rfl

variable (b : Basis ι ℤ (𝓞 K))

def coord (i : ι) : Over K R →ₗ[R] R := (b.baseChange R).coord i

lemma coord_apply (i) (x : Over K R) :
    coord b i x = (b.baseChange R).repr x i := by rfl

lemma ext {x y : Over K R} (h : ∀ i, coord b i x = coord b i y) : x = y :=
  (b.baseChange R).repr.injective (Finsupp.ext h)

@[simp] lemma coord_tmul (i) (x : R) (y : 𝓞 K) :
    coord b i (x ⊗ₜ y) = x * (b.repr y i : R) := by
  rw [coord_apply,Basis.baseChange_repr_tmul,zsmul_eq_mul,mul_comm]

@[simp] lemma coord_ofR (i) (y : 𝓞 K) :
    coord b i (ofR R y) = (b.repr y i : R) := by simp [ofR_apply]

@[simp] lemma coord_ofL_mul (i) (r : R) (x : Over K R) :
    coord b i (ofL K r * x) = r * coord b i x := by
  rw [ofL, ← Algebra.smul_def,map_smul,smul_eq_mul]

@[simp] lemma coord_lmap (f : R →+ S) (x : Over K R) (i) :
    coord b i (lmap f x) = f (coord b i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r y =>
    simp only [lmap_tmul, coord_apply, Basis.baseChange_repr_tmul, map_zsmul]
  | _ => simp_all

@[simp] lemma coord_map (i) (f : R →+* S) (x : Over K R) :
    coord b i (map f x) = f (coord b i x) :=
  coord_lmap b f.toAddMonoidHom x i

lemma surj [Finite ι] (c : ι → R) : ∃ x, ∀ i, coord b i x = c i :=
  ⟨(b.baseChange R).equivFun.symm c, fun i => (b.baseChange R).coord_equivFun_symm i c⟩

lemma expand [Fintype ι] (x : Over K R) :
    ∑ i, ofL K (coord b i x) * ofR R (b i) = x := by
  simpa only [Basis.baseChange_apply, coord_apply,ofR_apply,ofL, ← Algebra.smul_def]
    using (b.baseChange R).sum_repr x

lemma ofL_dvd (r : R) (x : Over K R) :
    ofL K r ∣ x ↔ ∀ i, r ∣ coord b i x := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · intro h
    -- Only the support of x in the basis needs to be finite.
    rw [← (b.baseChange R).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
    apply Finset.dvd_sum
    intro i _
    apply dvd_trans (map_dvd (ofL K) (h i))
    exact ⟨(b.baseChange R) i, Algebra.smul_def (coord b i x) ((b.baseChange R) i)⟩

variable {α : Type*} [NumberField K]

private lemma pi_bijective : Function.Bijective
    (RingHom.pi (fun a : α => map (K := K) (Pi.evalRingHom (fun _ => R) a))) := by
  -- In basis coordinates, evaluation swaps the basis index and the argument in α.
  let b := NumberField.RingOfIntegers.basis K
  let coords := Equiv.piCongrRight (fun _ : α => (b.baseChange R).equivFun.toEquiv)
  refine (Equiv.comp_bijective _ coords).mp ?_
  change Function.Bijective (fun (x : Over K (α → R)) (a : α) i =>
    coord b i (map (Pi.evalRingHom _ a) x))
  simp_rw [coord_map]
  exact (Equiv.piComm (fun _ (_ : α) => R)).bijective.comp
    (b.baseChange (α → R)).equivFun.bijective

variable (K R α) in
def pi : Over K (α → R) ≃+* (α → Over K R) := RingEquiv.ofBijective _ pi_bijective

lemma pi_apply (x : Over K (α → R)) (a : α) :
    (pi K R α) x a = map (Pi.evalRingHom _ a) x := by rfl

@[simp] lemma coord_pi_symm (x : α → Over K R) (i) :
    coord b i ((pi K R α).symm x) = fun a => coord b i (x a) := by
  funext a
  change Pi.evalRingHom (fun _ => R) a (coord b i ((pi K R α).symm x)) = _
  rw [← coord_map, ← pi_apply, RingEquiv.apply_symm_apply]

end Over

end OAI.NumberTheory.RankCircuits
