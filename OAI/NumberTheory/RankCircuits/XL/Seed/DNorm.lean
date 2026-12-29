/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Approx
public import Mathlib.RingTheory.FractionalIdeal.Norm

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

/-! Norms of divisors and indices of lattices. -/

variable {K : Type*} [Field K] [NumberField K]

namespace D

def norm (I : D K) : ℚ := FractionalIdeal.absNorm I.fi.val

lemma norm_pos (I : D K) : 0 < I.norm :=
  lt_of_le_of_ne' (FractionalIdeal.absNorm_nonneg _)
    (fun h ↦ I.fi.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h))

lemma norm_ne (I : D K) : I.norm ≠ 0 := I.norm_pos.ne'

@[simp] lemma norm_zero : (0 : D K).norm = 1 := by simp [D.norm]

lemma norm_add (I J : D K) : D.norm (I+J) = I.norm * J.norm := by
  simp [D.norm,fi_add]

lemma norm_neg (I : D K) : D.norm (-I) = I.norm⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← norm_add,neg_add_cancel,norm_zero])

lemma norm_sub (I J : D K) : D.norm (I-J) = I.norm / J.norm := by
  rw [sub_eq_add_neg,norm_add,norm_neg,div_eq_mul_inv]

lemma norm_atom (v : V K) : v.atom.norm = v.q := by
  rw [D.norm,fi_atom]
  exact FractionalIdeal.coeIdeal_absNorm ..

lemma norm_divisor (x : Kˣ) :
    (divisor (x : K)).norm = |Algebra.norm ℚ (x : K)| := by
  rw [D.norm,fi_divisor]
  exact FractionalIdeal.absNorm_span_singleton ..

lemma rel_base {I : D K} (hI : 0 ≤ I) :
    (I.lat.relIndex (lat 0) : ℚ) = I.norm := by
  let f := (algebraMap (𝓞 K) K).toAddMonoidHom
  obtain ⟨P,h⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    (show I.fi.val ≤ 1 from fi_int hI)
  have hc : I.lat.comap f = P.toAddSubgroup := by
    ext y
    change (y : K) ∈ I.fi.val ↔ y ∈ P
    rw [← h, FractionalIdeal.mem_coeIdeal]
    simp [IsFractionRing.injective (𝓞 K) K |>.eq_iff]
  have hm : (0 : D K).lat = AddSubgroup.map f ⊤ := by
    ext x; simp only [lat_zero, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]; rfl
  rw [hm, ← AddSubgroup.relIndex_comap,hc,AddSubgroup.relIndex_top_right,
    D.norm,← h,FractionalIdeal.coeIdeal_absNorm]
  rfl

lemma scale (I : D K) (x : Kˣ) :
    I.lat.map (AddMonoidHom.mulLeft (x : K)) = lat (divisor (x : K) + I) := by
  ext y
  refine ⟨?_,fun h ↦ ?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact mul_lat ((lat_iff x.ne_zero).mpr le_rfl) hz
  have := mul_lat ((lat_iff (inv_ne_zero x.ne_zero)).mpr le_rfl) h
  rw [divisor_inv, neg_add_cancel_left] at this
  exact ⟨_,this,mul_inv_cancel_left₀ x.ne_zero y⟩

lemma rel_add (J : D K) {I : D K} (h : 0 ≤ I) :
    ((lat (J+I)).relIndex J.lat : ℚ) = I.norm := by
  -- Translation by J preserves the quotient module up to isomorphism.
  rw [← rel_base h]
  exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr
    (FractionalIdeal.quotientEquiv J.fi.val (J+I).fi.val (0 : D K).fi.val I.fi.val
      (by rw [fi_add, fi_zero, Units.val_one, one_mul, Units.val_mul])
      (fi_le.mpr (le_add_of_nonneg_right h)) (fi_le.mpr h)
      I.fi.ne_zero J.fi.ne_zero).toEquiv)

/-- Norm of effective divisors as natural number. -/
def size (I : D K) := I.lat.relIndex (lat 0)

lemma cast_size {I : D K} (h : 0 ≤ I) : (I.size : ℚ) = I.norm := rel_base h

lemma size_pos {I : D K} (h : 0 ≤ I) : 0 < I.size :=
  Nat.cast_pos (α := ℚ) |>.mp (by rw [cast_size h]; exact I.norm_pos)

@[simp] lemma size_zero : (0 : D K).size = 1 :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size le_rfl,norm_zero,Nat.cast_one])

lemma size_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    size (I+J) = I.size * J.size :=
  Nat.cast_injective (R := ℚ) (by
    rw [cast_size (add_nonneg hi hj),norm_add,Nat.cast_mul,cast_size hi,cast_size hj])

lemma size_atom (v : V K) : v.atom.size = v.q :=
  Nat.cast_injective (R := ℚ) (by rw [cast_size v.atom_nn,norm_atom])

section
variable (J : D K) {F : D K}

def cellEq (h : 0 ≤ F) : Fin F.size ≃ (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) := by
  have hc : Nat.card (J.lat ⧸ (lat (J+F)).addSubgroupOf J.lat) = F.size :=
    Nat.cast_injective (R := ℚ) ((rel_add J h).trans (cast_size h).symm)
  have := Nat.finite_of_card_ne_zero (hc.trans_ne (size_pos h).ne')
  exact (Finite.equivFinOfCardEq hc).symm

def rep (h : 0 ≤ F) (i : Fin F.size) : K := (J.cellEq h i).out.val

lemma rep_mem (h : 0 ≤ F) (i : Fin F.size) : J.rep h i ∈ J.lat :=
  (J.cellEq h i).out.prop

lemma rep_cover (h : 0 ≤ F) {x : K} (hx : x ∈ J.lat) :
    ∃ i, x - J.rep h i ∈ lat (J+F) := by
  let y : J.lat := ⟨x,hx⟩
  obtain ⟨i,e⟩ := (J.cellEq h).surjective (y : J.lat ⧸ _)
  have H := QuotientAddGroup.eq_iff_sub_mem.mp
    (e.symm.trans (Quotient.out_eq _).symm)
  exact ⟨i,H⟩

lemma rep_sep (h : 0 ≤ F) {i j : Fin F.size}
    (he : J.rep h i - J.rep h j ∈ lat (J+F)) : i = j := by
  apply (J.cellEq h).injective
  refine (Quotient.out_eq _).symm.trans (Eq.trans ?_ (Quotient.out_eq _))
  exact QuotientAddGroup.eq_iff_sub_mem.mpr he

lemma sum_rep {A α : Type*} [AddCommMonoid A] [Fintype α] (h : 0 ≤ F) (f : K → A)
    (periodic : ∀ x ∈ J.lat, ∀ y ∈ J.lat, x-y ∈ lat (J+F) → f x = f y)
    (r : α → K) (ca : Fintype.card α = F.size)
    (mem : ∀ i, r i ∈ J.lat) (sep : ∀ i j, r i - r j ∈ lat (J+F) → i = j) :
    ∑ i, f (J.rep h i) = ∑ j, f (r j) := by
  choose g hg using fun i ↦ J.rep_cover h (mem i)
  have inj : Function.Injective g := by
    intro i j e
    have := sub_mem (hg i) (hg j)
    rw [e, sub_sub_sub_cancel_right] at this
    exact sep i j this
  exact (Fintype.sum_equiv (Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simpa⟩)) _ _
    (fun i ↦ periodic _ (mem i) _ (J.rep_mem ..) (hg i))).symm

def repEquiv (h : 0 ≤ F) : Fin F.size × lat (J + F) ≃ J.lat :=
  let H := (lat (J + F)).addSubgroupOf J.lat
  let e : lat (J + F) ≃ H :=
    (AddSubgroup.addSubgroupOfEquivOfLe (lat_le.mpr (le_add_of_nonneg_right h))).symm.toEquiv
  -- The fiber over q is the translate of H by its chosen representative.
  let fiber (q : J.lat ⧸ H) : H ≃ {x : J.lat // (x : J.lat ⧸ H) = q} :=
    (Equiv.addLeft q.out).subtypeEquiv fun x ↦ by
      change x ∈ H ↔ (↑(q.out + x) : J.lat ⧸ H) = q
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', add_eq_left,
        QuotientAddGroup.eq_zero_iff]
  ((J.cellEq h).prodCongr e).trans ((Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight fiber).trans (Equiv.sigmaFiberEquiv QuotientAddGroup.mk)))

lemma repEquiv_val (h : 0 ≤ F) (i : Fin F.size) (x : lat (J+F)) :
    (J.repEquiv h (i,x)).val = J.rep h i + x.val := rfl

end
end D
