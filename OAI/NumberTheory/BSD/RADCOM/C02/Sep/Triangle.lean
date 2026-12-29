/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Stack
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Signal

/-!
# A volume bound for overlapping boxes

Take a row sum of two boxes. A shear makes the two copies of every common
column agree on the first row block. Recover the common columns on the
second block by subtraction. A single binary signal separates these columns
from those of the union, with cost independent of the dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil T
open scoped Classical

variable {A E : Type}
variable {x y z : QBox A E}

namespace QBox

lemma concat_mono {x' y y' : QBox A E} (hx : x ≤ x') (hy : y ≤ y') :
    x.concat y ≤ x'.concat y' :=
  concat_le (hx.trans (le_concat_left ..)) (hy.trans (le_concat_right ..))

lemma Has.sub {u v r} (hu : x.Has u r) (hv : x.Has v r) : x.Has (u - v) r := by
  obtain ⟨b,hb,h⟩ := hu
  obtain ⟨c,hc,h'⟩ := hv
  refine ⟨fun i => b i - c i, fun i hi => ?_, by simp [h,h',sub_mul, Finset.sum_sub_distrib]⟩
  by_cases he : b i = 0
  · apply hc; simpa [he] using hi
  · exact hb _ he

namespace Surgery

private abbrev source (x y z : QBox A E) := (x.concat z).plus (y.concat z)
private abbrev target (x y z : QBox A E) := (x.concat y).plus z

/-- The y columns also reach the second row block until we take the face. -/
private abbrev stage (x y z : QBox A E) :=
  let t := target x y z
  {
    t with
    col := fun c a =>
      t.col c
        (Sum.elim (Sum.elim (fun _ => a) (fun _ => Sum.inl (Sum.elim id id a))) (fun _ => a) c)
  }

private lemma stage_full [Finite A] (hx : x.Full) (hz : z.Full) :
    (stage x y z).Full := by
  let := Fintype.ofFinite A
  refine full_iff.mpr ?_
  rintro b hb (a | a)
  · refine full_iff.mp hx (b ∘ Sum.inl) (fun c i => ?_) a
    simpa [stage, target, plus] using! hb (.inl (.inl c)) (.inl i)
  · refine full_iff.mp hz (b ∘ Sum.inr) (fun c i => ?_) a
    simpa [stage, target, plus] using hb (.inr c) (.inr i)

private def shear (A : Type) : (A ⊕ A → ℚ) ≃ₗ[ℚ] (A ⊕ A → ℚ) where
  toFun v := Sum.elim (fun a => v (.inl a) + v (.inr a)) (fun a => v (.inr a))
  invFun v := Sum.elim (fun a => v (.inl a) - v (.inr a)) (fun a => v (.inr a))
  map_add' := by intros; ext (_ | _) <;> simp; abel
  map_smul' := by intros; ext (_ | _) <;> simp [mul_add]
  left_inv v := by ext (_ | _) <;> simp
  right_inv v := by ext (_ | _) <;> simp

/-- Fold the alphabets together, then output on the side selected by the signal. -/
private def fold (E : Type) (b : Bool) : (E ⊕ E → ℚ) →ₗ[ℚ] (E ⊕ E → ℚ) where
  toFun v :=
    let w i := v (.inl i) + v (.inr i)
    if b then Sum.elim 0 w else Sum.elim w 0
  map_add' := by intros; cases b <;> ext (_ | _) <;> simp <;> abel
  map_smul' := by intros; cases b <;> ext (_ | _) <;> simp [mul_add]

private lemma obtain_stage {u : QBox (A ⊕ A) (E ⊕ E)}
    (h : ∀ b, ((source x y z).mix (shear A)).pass (fold E b) ≤ u) :
    stage x y z ≤ u := by
  apply le_of_columns
  rintro ((c | c) | c)
  case' inl.inl => refine (column_le (h false) (.inl (.inl c))).like ?_
  case' inl.inr => refine (column_le (h false) (.inr (.inl c))).like ?_
  case' inr => refine ((column_le (h true) (.inr (.inr c))).sub
    (column_le (h true) (.inl (.inr c)))).like ?_
  all_goals
    rintro (_ | _) (_ | _) <;> simp [plus, concat, pass, mix, fold, shear]

end Surgery
end QBox

namespace Sep.Fare
open QBox Surgery Real
variable (f : Fare) [Finite A] [Finite E] [Nonempty A]

/-- Joining two boxes can only charge their common part once, up to the
price of a binary signal on each row block. -/
lemma w_union (hz : z.Full) (hx : z ≤ x) (hy : z ≤ y) :
    f.w (x.concat y) + f.w z ≤ f.w x + f.w y + 2 * f.h := by
  have fx := hz.mono hx
  have fy := hz.mono hy
  have hs : (source x y z).Full := (fx.concat z).plus (fy.concat z)
  have ht := stage_full (y := y) fx hz
  have face : f.w (target x y z) ≤ f.w (stage x y z) := by
    refine f.w_face ht (Sum.elim (fun _ => 1) (fun _ => 0))
      (Sum.elim (fun _ => 1) (fun _ => 0)) ?_ ?_ ((fx.concat y).plus hz)
    · rintro (_ | _) (_ | _) i <;> simp [plus]
    · rintro ((_ | _) | _) (_ | _) i <;> simp [plus]
  have h := face.trans (f.w_call (hs.mix (shear A)) ht (fun _ => 0) (fold E)
    (fun _ h => obtain_stage (by simpa only [shift_zero] using h)))
  rw [w_mix _ hs] at h
  unfold source target at h
  rw [w_plus _ (fx.concat _) hz, w_plus _ (fx.concat _) (fy.concat _)] at h
  simp only [zero_div, exp_zero, Fintype.sum_bool, one_add_one_eq_two] at h
  have c := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) f.pos.le
  linarith [f.w_mono (fx.concat z) (concat_le le_rfl hx),
    f.w_mono (fy.concat z) (concat_le le_rfl hy)]

end Sep.Fare
end OAI.NumberTheory.BSD.RADCOM
