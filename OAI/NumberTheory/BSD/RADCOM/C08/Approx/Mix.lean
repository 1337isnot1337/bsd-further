/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CutFacts
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Fintype

/-!
# Locality, random operators and color changes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open scoped BigOperators
open Set

namespace Colors

variable {I : Type} [Finite I] {s t : Set ℕ}

/-- Fresh colors away from finite set. -/
theorem fresh (hs : s.Finite) (I : Type) [Finite I]
    : ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∉ s := by
  have hi := hs.infinite_compl
  let := hi.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat I
  let f := Infinite.natEmbedding ↥(sᶜ)
  exact
    ⟨fun i => ↑(f (g i)), Subtype.val_injective.comp (f.injective.comp hg), fun i => (f (g i)).2⟩

/-- Rename a finite palette while fixing a disjoint finite set. -/
theorem extend
    (hs : s.Finite)
    {f g : I → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) (hfs : ∀ i, f i ∉ s)
    (hgs : ∀ i, g i ∉ s)
    : ∃ σ : Equiv.Perm ℕ, EqOn σ id s ∧ ∀ i, σ (f i) = g i := by
  let := Fintype.ofFinite I
  let : Fintype {x // x ∈ s} := hs.fintype
  obtain ⟨σ, hσ⟩ :=
    Equiv.Perm.exists_extending_pair (Sum.elim f (Subtype.val : s → ℕ)) (Sum.elim g Subtype.val)
      (Sum.elim_injective.mpr ⟨hf, Subtype.val_injective, fun i b he => hfs i (he.symm ▸ b.2)⟩)
      (Sum.elim_injective.mpr ⟨hg, Subtype.val_injective, fun i b he => hgs i (he.symm ▸ b.2)⟩)
  exact ⟨σ, fun i hi => hσ (.inr ⟨i, hi⟩), fun i => hσ (.inl i)⟩

/-- Many disjoint fresh copies of a finite palette. -/
theorem copies (hs : s.Finite) (ht : t.Finite) (hd : Disjoint s t) (I : Type) [Finite I]
    : ∃ σ : I → Equiv.Perm ℕ,
      (∀ i, EqOn (σ i) id s) ∧ (∀ i, Disjoint (s ∪ t) (σ i '' t))
        ∧ Pairwise (fun i j => Disjoint (σ i '' t) (σ j '' t)) := by
  let := ht.fintype
  obtain ⟨g, hg, hn⟩ := fresh (hs.union ht) (I × t)
  have he (i : I) :=
    extend hs
      (g := fun x => g (i, x))
      Subtype.val_injective
      (fun _ _ h => (Prod.mk.inj (hg h)).2)
      (fun x => disjoint_left.mp hd.symm x.2)
      (fun x hh => hn (i, x) (.inl hh))
  choose σ hσ hσg using he
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro i
    rw [disjoint_right]
    rintro _ ⟨x, hx, rfl⟩
    exact (hσg i ⟨x, hx⟩).symm ▸ hn (i, ⟨x, hx⟩)
  · intro i j ne
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact ne (Prod.mk.inj (hg ((hσg i ⟨x, hx⟩).symm.trans (he.symm.trans (hσg j ⟨y, hy⟩))))).1

end Colors

variable {R : Type*} [Ring R] [Lab R] {f g : R} {σ : Equiv.Perm ℕ} {s t : Set ℕ} {U : Cut R}

theorem Cut.Local.move (h : U.Local s) (hm : MapsTo σ s t) : (U.move σ).Local t := by
  obtain ⟨_, hf, rfl⟩ := h
  rw [Cut.move_im]
  exact (hf.move hm).im

@[simp]
theorem Cut.move_symm (σ : Equiv.Perm ℕ) (U : Cut R) : (U.move σ.symm).move σ = U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  simp

/-- Ring commutator. -/
def cm (f g : R) := f * g - g * f

theorem out.cm_symm (f g : R) (U : Cut R) : out (cm f g) U = out (cm g f) U := out.symmetry ..

theorem out.cm_move (σ : Equiv.Perm ℕ) (f g : R) (U : Cut R)
    : out (cm (ren σ f) (ren σ g)) (U.move σ) = out (cm f g) U := by
  simp only [cm, ← map_mul, ← map_sub, out.move]

/-- If the operators indexed by `s` fix `U`, the cost of imposing their fixed-point
equations on any subcut of `U.map f` is bounded by the commutator ranks on `U`. -/
theorem Cut.mass_fixed_le {I : Type*} {D W : Cut R} (hd : D ≤ U.map f)
    (s : Finset I) (a : I → R) (fix : ∀ i ∈ s, U.Fixed (a i))
    (into : ∀ x ∈ D, (∀ i ∈ s, a i * x = x) → x ∈ W) :
    mass D ≤ mass W + ∑ i ∈ s, out (cm (a i) f) U := by
  refine (D.mass_inf_kers s (fun i => a i - 1)).trans ?_
  refine add_le_add (mass_mono ?_) (Finset.sum_le_sum ?_)
  · intro x hx
    apply into x hx.1
    intro i hi
    have h := mem_ker.mp (Cut.mem_inf_finset.mp hx.2 i hi)
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  · intro i hi
    -- On U the defect (a i - 1) f is exactly the commutator.
    refine (out.mono _ hd).trans_eq ?_
    rw [← out.mul]
    apply out.congr
    intro x hx
    simp only [cm, sub_mul, one_mul, mul_assoc, fix i hi hx]

/-- Block sum value. -/
def Cells.roll {I : Type*} [Fintype I] {j : ℕ} (C : Cells R I j) (v : I → R) : R :=
  ∑ i, C.cell i * v i

section
variable {I : Type*} [Fintype I] {j : ℕ}

namespace Cells

variable (C : Cells R I j) {v : I → R}

theorem roll_const (f : R) : C.roll (fun _ => f) = f := by
  rw [roll, ← Finset.sum_mul, C.meas.complete, one_mul]

theorem roll_sub (v w : I → R) :
    C.roll v - C.roll w = C.roll (fun i => v i - w i) := by
  simp only [roll, mul_sub, Finset.sum_sub_distrib]

/-- Each left block selects the matching row of the right factor. -/
theorem roll_mul (hv : ∀ i, On {j}ᶜ (v i)) (w : I → R) :
    C.roll v * C.roll w = C.roll (fun i => v i * w i) := by
  unfold roll
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (C.loc i).comm (hv i) disjoint_compl_right
  rw [h.eq, mul_assoc, cell_sum C.meas, cross h.symm]

theorem roll_on (hj : j ∈ s) (h : ∀ i, On s (v i)) : On s (C.roll v) :=
  Lab.on_sum fun i _ => ((C.loc i).mono (singleton_subset_iff.mpr hj)).mul (h i)

/-- On an input cut away from the selector color, equal cells give the
uniform average of the output ranks of the local values. -/
theorem out_roll (hv : ∀ i, On {j}ᶜ (v i)) (hU : U.Local {j}ᶜ) :
    out (C.roll v) U = 𝔼 i, out (v i) U := by
  obtain ⟨g, hg, rfl⟩ := hU
  have loc i := (hv i).mul hg
  rw [out.im_eq, roll, Finset.sum_mul]
  simp only [mul_assoc]
  rw [rk_sum_blocks _ C.meas.toOrthogonalIdempotents (fun i => v i * g)
    (fun i => (C.loc i).comm (loc i) disjoint_compl_right)]
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(C.loc i).rk_mul (loc i) disjoint_compl_right, C.mass, out.im_eq]

theorem out_cm_roll (hv : ∀ i, On {j}ᶜ (v i)) (hg : On {j}ᶜ g) (hU : U.Local {j}ᶜ) :
    out (cm (C.roll v) g) U = 𝔼 i, out (cm (v i) g) U := by
  conv_lhs => rw [← C.roll_const g, cm, C.roll_mul hv, C.roll_mul (fun _ => hg), C.roll_sub]
  exact C.out_roll (fun i => ((hv i).mul hg).sub (hg.mul (hv i))) hU

end Cells
end

variable {I : Type*} [Fintype I]

/--
Weak random support test: commutation error dominated by expectation
of worst errors on each sample support. Target cut and other operator are
away from local random colors.
-/
def Mix (patch : I → Set ℕ) (rand : Set ℕ) (f : R) : Prop :=
  ∀ ⦃U : Cut R⦄,
    U.Local randᶜ
      → ∀ ⦃g : R⦄,
        On randᶜ g
          → ∀ d : I → ℝ,
            (∀ i, ∀ x : R, On (patch i) x → out (cm x g) U ≤ d i) → out (cm f g) U ≤ 𝔼 i, d i

namespace Mix

variable {patch patch' : I → Set ℕ}

theorem mono (hf : Mix patch s f) (hp : ∀ i, patch i ⊆ patch' i) (hs : s ⊆ t) : Mix patch' t f := by
  intro U hU g hg d h
  exact hf (hU.mono (compl_subset_compl.mpr hs)) (hg.mono (compl_subset_compl.mpr hs)) d
    (fun i x hx => h i x (hx.mono (hp i)))

theorem move (hf : Mix patch s f) (hp : ∀ i, MapsTo σ (patch i) (patch' i)) (hs : MapsTo σ s t)
    : Mix patch' t (ren σ f) := by
  intro U hU g hg d h
  have hs' : MapsTo σ.symm tᶜ sᶜ := by
    intro x hx hx'
    exact hx (by simpa using hs hx')
  have he (x : R) := out.cm_move σ x (ren σ.symm g) (U.move σ.symm)
  simp only [Lab.ren_symm, Cut.move_symm] at he
  rw [he]
  exact hf (hU.move hs') (hg.move hs') d (fun i x hx => by
    rw [← he]
    exact h i _ (hx.move (hp i)))

theorem selector
    {j : ℕ} (C : Cells R I j) {v : I → R}
    (loc : ∀ i, On {j}ᶜ (v i)) (hj : j ∈ s) (hv : ∀ i, On (patch i) (v i))
    : Mix patch s (C.roll v) := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [C.out_cm_roll loc (hg.mono le) (hU.mono le)]
  exact Finset.expect_le_expect fun i _ => h i _ (hv i)

theorem average
    {J : Type*} [Fintype J] [Nonempty J]
    {j : ℕ} (C : Cells R J j) {v : J → R}
    (loc : ∀ i, On {j}ᶜ (v i)) (hj : j ∈ s) (hv : ∀ i, Mix patch s (v i))
    : Mix patch s (C.roll v) := by
  intro U hU g hg d h
  have le : sᶜ ⊆ {j}ᶜ := compl_subset_compl.mpr (singleton_subset_iff.mpr hj)
  rw [C.out_cm_roll loc (hg.mono le) (hU.mono le)]
  exact Finset.expect_le Finset.univ_nonempty fun i _ => hv i hU hg d h

open Classical in
theorem cross
    (hf : Mix patch s f) (hg : Mix patch' t g) (hu : U.Local sᶜ) (hu' : U.Local tᶜ) (hfg : On sᶜ g)
    (hp : ∀ i, patch i ⊆ tᶜ)
    : out (cm f g) U ≤ (𝔼 i, 𝔼 j, if Disjoint (patch i) (patch' j) then (0:ℝ) else 1) * mass U := by
  simp only [Finset.expect_mul]
  apply hf hu hfg
  intro i x hx
  rw [out.cm_symm]
  apply hg hu' (hx.mono (hp i))
  intro j y hy
  split
  · next hd =>
      have he : cm y x = 0 := sub_eq_zero.mpr (hy.comm hx hd.symm).eq
      rw [zero_mul, he]
      exact (out.le_rk ..).trans Lab.rk_zero.le
  · rw [one_mul]
    exact out.le ..

end Mix
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
