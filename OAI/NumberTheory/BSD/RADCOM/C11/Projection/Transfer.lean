/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.GrAssign
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Defs
public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Code.Tests
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Hom
import Mathlib.Tactic.Linarith

namespace OAI.NumberTheory.BSD.RADCOM.C11.Projection
noncomputable section
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Sheet.Ob.Hom

variable {C : Sheet} {W : C.Ob} {T S J K : Type} [Fintype J]

section
variable (μ : MatrixUnits J W.End)

private def mix (x : J → C.El) (i : J) : C.El :=
  ∑ j, (μ.e j i).arr (x j)

private lemma unmix (x : J → C.El) (hx : ∀ j, x j ∈ W.full) (i : J) :
    mix μ (mix μ x) i = x i := by
  classical
  have h (j : J) : (μ.e j i).arr (mix μ x j) = (μ.e j j).arr (x i) := by
    rw [mix, map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · change (μ.e j i * μ.e i j).arr _ = _
      rw [μ.mul_same]
    · intro l _ h
      change (μ.e j i * μ.e l j).arr _ = _
      rw [μ.mul_ne _ _ _ _ h.symm]
      rfl
  rw [mix]
  simp only [h]
  rw [← Ob.sumAll_apply (fun j => (μ.e j j).on),
    ← Ob.Hom.arr_sumAll, μ.sum, Ob.Hom.arr_one]
  exact C.pr_self W (hx i)

private lemma mix_mem_iff {U : C.Cut} (stable : ∀ i j, (μ.e i j).arr.map U ≤ U)
    (x : J → C.El) (hx : ∀ j, x j ∈ W.full) :
    (∀ i, mix μ x i ∈ U) ↔ (∀ i, x i ∈ U) := by
  have h (y : J → C.El) (hy : ∀ i, y i ∈ U) (i) : mix μ y i ∈ U :=
    U.sum_mem (fun j _ => Arr.map_le_iff.mp (stable j i) _ (hy j))
  exact ⟨fun hy i => (unmix μ x hx i) ▸ h _ hy i, h x⟩

end

variable (f : SectCode W T) (g : K → SectCode W S)
variable (b : S → T) (k : K → S → J)
variable (μ : MatrixUnits J W.End)

/-- Slots over `f` can be read using the family `g`. -/
@[expose] public def Transfer : Prop :=
  ∀ c i, ∃ φ : f.obj.Hom (g c).obj, ∀ s,
    (g c).eval s ⊚ₜ φ = μ.e i (k c s) ⊚ₜ f.eval (b s)

variable [Fintype K]

local notation "F" => (stack (fun _ : J => f.obj))
local notation "G" => (stack (fun c => SectCode.obj (g c)))

variable {f g b k μ}

private lemma exists_stacked (h : Transfer f g b k μ) :
    ∃ Φ, (Φ :ₒ (F).total ⟶ (G).total) ∧
    ∀ c s x, (g c).ev s ((G).pr c (Φ x)) =
      mix μ (fun i => f.ev (b s) ((F).pr i x)) (k c s) := by
  choose φ hφ using h
  refine ⟨(F).mat G (fun c i => (φ c i).arr), ⟨rfl,rfl⟩, ?_⟩
  intro c s x
  rw [(F).pr_mat_apply G (fun c i => (φ c i).on), map_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (fun t => Ob.Hom.arr t ((F).pr i x)) (hφ c i s))

variable [C.Length] [C.Complete]

private lemma le_box_via_iff (A : C.Cut) (S' : Set S) (U : C.Cut) :
    A ≤ (G).box (fun c => (g c).via S' U) ↔
      A ≤ (G).total.full ∧
        ∀ x ∈ A, ∀ c, ∀ s ∈ S', (g c).ev s ((G).pr c x) ∈ U := by
  constructor
  · intro h
    exact ⟨h.trans ((G).box_le_full _),
      fun x hx c s hs => (g c).ev_mem_via _ _ hs ((G).pr_mem_of_mem_box (h hx) c)⟩
  · rintro ⟨ha,h⟩
    rw [(G).le_box_iff ha]
    intro c
    rw [(g c).le_via_iff]
    refine ⟨?_,fun s hs => ?_⟩
    · simpa using ((G).pr c).map_le_full A
    · rw [← Arr.map_comp]
      exact Arr.map_le_iff.mpr (fun x hx => h x hx c s hs)

private lemma comap_box_via
    (cover : ∀ t i, ∃ c s, b s = t ∧ k c s = i)
    {Φ} (hΦ : Φ :ₒ (F).total ⟶ (G).total)
    (h : ∀ c s x, (g c).ev s ((G).pr c (Φ x)) =
      mix μ (fun i => f.ev (b s) ((F).pr i x)) (k c s))
    {U : C.Cut} (stable : ∀ i j, (μ.e i j).arr.map U ≤ U)
    (R : Set T) :
    Φ.comap ((G).box fun c => (g c).via (b ⁻¹' R) U) =
      (F).box (fun _ => f.via R U) := by
  have test (x : C.El) (t) :=
    mix_mem_iff μ stable (fun i => f.ev t ((F).pr i x))
      (fun i => by simpa using (f.ev t).apply_mem ((F).pr i x))
  refine eq_of_forall_le_iff (fun A => ?_)
  rw [le_box_via_iff (g := fun _ => f)]
  constructor
  · intro ha
    refine ⟨by simpa [hΦ.src] using ha.trans (Φ.comap_le_full _), ?_⟩
    intro x hx i t ht
    refine (test x t).mp ?_ i
    intro j
    obtain ⟨c,s,rfl,rfl⟩ := cover t j
    rw [← h]
    exact (g c).ev_mem_via _ _ ht
      ((G).pr_mem_of_mem_box (Arr.mem_comap.mp (ha hx)).2 c)
  · rintro ⟨ha,h'⟩
    rw [← Arr.map_le_iff_le_comap (by rwa [hΦ.src]), le_box_via_iff]
    refine ⟨by simpa [hΦ.tgt] using Φ.map_le_full A, ?_⟩
    intro y hy c s hs
    obtain ⟨x,hx,rfl⟩ := Arr.mem_map.mp hy
    rw [h]
    exact (test x (b s)).mpr (fun i => h' x hx i _ hs) _

/-- Projection loss imposing constraints on all sites. -/
@[expose] public def loss (f : SectCode W T) (R : Set T) (U V : C.Cut) : ℝ :=
  len (f.through V ⊓ f.via R U) - len (f.through U)

private lemma sum_loss (S' : Set S) (U V : C.Cut) :
    ∑ c, loss (g c) S' U V =
      len ((G).box (fun c => (g c).through V) ⊓ (G).box (fun c => (g c).via S' U)) -
      len ((G).box (fun c => (g c).through U)) := by
  simp only [loss, Finset.sum_sub_distrib]
  rw [← Stack.box_inf, Stack.len_box, Stack.len_box]
  · exact fun c => (g c).through_le_full _
  · exact fun c => inf_le_left.trans ((g c).through_le_full _)

public lemma Transfer.le (h : Transfer f g b k μ)
    (cover : ∀ t i, ∃ c s, b s = t ∧ k c s = i)
    {U V : C.Cut} (le : U ≤ V)
    (hu : ∀ i j, (μ.e i j).arr.map U ≤ U)
    (hv : ∀ i j, (μ.e i j).arr.map V ≤ V)
    (R : Set T) :
    Fintype.card J * loss f R U V ≤ ∑ c, loss (g c) (b ⁻¹' R) U V := by
  obtain ⟨Φ,hΦ,h'⟩ := exists_stacked h
  rw [show Fintype.card J * loss f R U V = ∑ _ : J, loss f R U V by simp,
    sum_loss (g := fun _ => f), sum_loss (g := g)]
  simp only [SectCode.through]
  rw [← comap_box_via cover hΦ h' hu, ← comap_box_via cover hΦ h' hv,
    ← comap_box_via cover hΦ h' hu, ← Arr.comap_inf, Set.preimage_univ]
  have incl := le_inf ((G).box_mono fun c => (g c).through_mono le)
    ((G).box_mono fun c => (g c).through_le_via (b ⁻¹' R) U)
  unfold SectCode.through at incl
  rw [← gap_of_ge (Φ.comap_mono incl), ← gap_of_ge incl]
  exact Φ.gap_comap_le _ _

/-! ## Restriction to finite sites -/

variable (f)

@[expose] public def error (D : Finset T) (U : C.Cut) : ℝ :=
  len (f.via D U) - len (f.through U)

public lemma error_nonneg (D : Finset T) (U : C.Cut) : 0 ≤ error f D U :=
  sub_nonneg.mpr (len_mono (f.through_le_via _ _))

public lemma error_full (D : Finset T) : error f D W.full = 0 := by simp [error]

variable {R D : Finset T} {U V : C.Cut}

public lemma siteLoss_le (hr : R ⊆ D) (le : U ≤ V) :
    siteLoss W D (f.evs (fun i : D => i.val)).im R U V ≤
      loss f R U V + (error f D V - error f D U) := by
  classical
  let e := fun i : D => i.val
  let t := fun i : D => if i.val ∈ R then U else V
  let X := f.tests e t
  have eq : siteLoss W D (f.evs e).im R U V = len X - len (f.via D U) := by
    unfold X
    rw [siteLoss, show f.via D U = f.tests e (fun _ => U) from rfl,
      f.tests_eq, f.tests_eq, Arr.len_comap, Arr.len_comap, add_sub_add_right_eq_sub]
  -- Only the two inclusions are needed for the valuation inequality.
  have hv : X ≤ f.via D V := by
    refine f.tests_mono e (show t ≤ fun _ => V from fun i => ?_)
    dsimp [t]
    split <;> [exact le; exact le_rfl]
  have hu : X ≤ f.via R U := by
    refine (f.le_via_iff _ _).mpr ⟨f.tests_le_full e t, fun i hi => ?_⟩
    have hi' : i ∈ R := hi
    simpa [t, e, hi'] using f.map_tests e t ⟨i, hr hi⟩
  rw [eq, loss, error, error]
  linarith only [len_val (f.through V) X, len_mono (inf_le_inf_left (f.through V) hu),
    len_mono (sup_le (f.through_le_via D V) hv)]

end
end OAI.NumberTheory.BSD.RADCOM.C11.Projection
