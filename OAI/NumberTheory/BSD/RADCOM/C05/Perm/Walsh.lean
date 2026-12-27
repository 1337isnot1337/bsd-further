/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Mixing
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Large sign displacement by a Walsh test
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.Sep
  Sheet

variable {D m : ℕ}

variable {I : Type} [Fintype I] [Nonempty I]

def tests (a : I → Fin D → ZMod 2) (h : Fintype.card I ≤ D) : Test D where
  k := Fintype.card I
  le := h
  g := signsMixer (a ∘ (Fintype.equivFin I).symm)

def rateSq (D n k : ℕ) := eps n + log k / log D

theorem fee_sq {D k : ℕ} (d : 1 ≤ D) (p : 1 ≤ k) (n : ℕ)
    : ((2 * eps n + fee D k) / 40) ^ 2 ≤ rateSq D n k := by
  have r : 0 ≤ log k / log D :=
    div_nonneg (log_nonneg (by exact_mod_cast p)) (log_nonneg (by exact_mod_cast d))
  unfold fee rateSq
  nlinarith [sq_sqrt r, eps_pos n, eps_le_one n,
    sq_nonneg (eps n - √(log k / log D))]

variable {C : Sheet} [C.Linear ℚ] [C.Length] [C.Complete]

def Controls (n : ℕ) (A : C.Ob) (x : (row A D).total.Flag) (a : I → Fin D → ZMod 2) : Prop :=
  (𝔼 i, (row A D).dispSign x (a i) ^ 2) ≤ rateSq D n (Fintype.card I) * D

/-- Prescribed sign families with a large Walsh displacement. -/
theorem separate
    {D₀} (sep : CatSep D₀ C)
    {n} (big : D₀ n ≤ D)
    (d : 2 ≤ D) (pow : D = 2 ^ m)
    {J : Type} [Fintype J] [Nonempty J]
    (p : I → Fin D → ZMod 2) (q : J → Fin D → ZMod 2) (i : Fintype.card I ≤ D)
    (j : Fintype.card J ≤ D)
    (si : ∃ t : ℕ, Fintype.card I = 2 ^ t ∧ 10 ^ 14 * t ≤ m)
    (sj : ∃ t : ℕ, Fintype.card J = 2 ^ t ∧ 10 ^ 14 * t ≤ m)
    : ∃ (A : C.Ob) (x : (row A D).total.Flag),
      A.rk = 1 ∧ Simple x ∧ InCap (-0.5) 0.5 x ∧ Controls n A x p ∧ Controls n A x q
        ∧ ∃ a, 2e-11 ^ 2 * D ≤ (row A D).dispSign x a ^ 2 := by
  let : NeZero D := ⟨by omega⟩
  let w : Words D := ⟨m, Fintype.equivOfCardEq (by simp [pow, ZMod.card])⟩
  let r : Request := ⟨n, D, d, w, ![tests p i, tests q j], m, pow, by
    intro h; fin_cases h
    · exact si
    · exact sj⟩
  obtain ⟨A, U, h⟩ := sep r big
  let V (i : Fin (grid r.p).n) : Set.Iic (row A r.D).total.full := ⟨U i, h.onRow i⟩
  have v : Antitone V := fun _ _ e => h.anti e
  let x : (row A r.D).total.Flag := (grid r.p).flag V
  have hx : (grid r.p).Supports x := (grid r.p).supports_flag _
  have uv : (fun i : r.ix => x.atCut (grid r.p i.succ)) = U := funext fun i =>
    congrArg Subtype.val (show cut x (grid r.p i.succ) = V i from (grid r.p).cut_flag v i)
  have eq {k} (a : Fin k → Fin D → ZMod 2) := catDispl_signs A r hx a
  have pos : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  let y := dil (1 / 40) x
  have controls {T : Type} [Fintype T] [Nonempty T] (a : T → Fin D → ZMod 2)
      (k : Fintype.card T ≤ D)
      (u : catDispl r A U _ (tests a k).g ≤ 2 * eps n + fee D (Fintype.card T)) :
      Controls n A y a := by
    have L := eq (a ∘ (Fintype.equivFin T).symm)
    rw [uv] at L
    have b := (pow_le_pow_left₀ (by unfold catDispl; positivity)
      (div_le_div_of_nonneg_right u (show (0 : ℝ) ≤ 40 by norm_num)) 2).trans
        (fee_sq (by omega) Fintype.card_pos n)
    simp only [tests] at b
    rw [L, div_le_iff₀ pos] at b
    exact (Fintype.expect_equiv (Fintype.equivFin T).symm _ _ (fun _ => rfl)).ge.trans b
  refine ⟨A, y, h.one, hx.simple.dil _, ?_, controls p i (h.upper 0), controls q j (h.upper 1), ?_⟩
  · convert hx.cap.dil (by norm_num : (0 : ℝ) ≤ 1 / 40) using 1 <;> norm_num [grid_lo, grid_hi]
  · have L := eq w.bit
    rw [uv] at L
    have lower : (2e-11 : ℝ) ≤ catDispl r A U _ (signsMixer w.bit) / 40 := by
      change _ ≤ catDispl r A U r.D r.w.diagonal / 40
      linarith [h.lower]
    have b := (pow_le_pow_left₀ (by norm_num) lower 2).trans L.le
    rw [le_div_iff₀ pos] at b
    obtain ⟨k, -, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j => (row A D).dispSign y (w.bit j) ^ 2) Finset.univ_nonempty
    refine ⟨w.bit k, b.trans ?_⟩
    exact (Finset.expect_le_expect hi).trans (Finset.expect_const Finset.univ_nonempty _).le

end OAI.NumberTheory.BSD.RADCOM.Permutations
