/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open AG

inductive Coord
  | X
  | Y
deriving DecidableEq, Inhabited

instance : Fintype Coord := ⟨{.X, .Y}, by rintro (_ | _) <;> simp⟩

def RationalLabel : Option KB → Prop
  | none => True
  | some a => ∃ q : ℚ, (q : KB) = a

variable {E : Curve}

namespace Coord

def deg : Coord → ℕ
  | X => 2
  | Y => 3

variable (d : Coord)

@[simp] lemma deg_X : X.deg = 2 := rfl
@[simp] lemma deg_Y : Y.deg = 3 := rfl

lemma two_le : 2 ≤ d.deg := by cases d <;> decide
lemma le_three : d.deg ≤ 3 := by cases d <;> decide
lemma pos : 0 < d.deg := lt_of_lt_of_le (by decide : 0 < 2) d.two_le

/-- Use the same coordinate for the affine label and the projective numerator. -/
def select {α : Type*} (x y : α) : α :=
  match d with
  | X => x
  | Y => y

lemma select_self {α : Type*} (x : α) : d.select x x = x := by
  cases d
  all_goals rfl

section Label
variable {F L : Type*} [Field F] [Field L]

/-- Projective coordinate label. -/
def label : E.Point F → Option F
  | .zero => none
  | .some x y _ => some (d.select x y)

@[simp] lemma label_zero : d.label (0 : E.Point F) = none := rfl
@[simp] lemma label_X_affine [E.Smooth F] (x y : F) (h) :
    X.label (E.affine x y h) = some x := rfl
@[simp] lemma label_Y_affine [E.Smooth F] (x y : F) (h) :
    Y.label (E.affine x y h) = some y := rfl

@[simp] lemma label_eq_none (P : E.Point F) : d.label P = none ↔ P = 0 := by
  cases P with
  | zero => exact iff_of_true rfl rfl
  | some => exact ⟨nofun, nofun⟩

lemma label_map (f : F →+* L) (P : E.Point F) :
    d.label (E.map f P) = (d.label P).map f := by
  cases d <;> cases P <;> rfl

lemma ext_label {P Q : E.Point F}
    (h : ∀ d : Coord, d.label P = d.label Q) : P = Q := by
  have hx := h X
  have hy := h Y
  cases P <;> cases Q <;> cases hx <;> cases hy <;> rfl

lemma rational_point {P : E.Point KB} (h : ∀ d : Coord, RationalLabel (d.label P)) :
    ∃ Q : E.Point ℚ, E.map (algebraMap ℚ KB) Q = P := by
  revert h
  refine E.cases ?_ ?_ P
  · exact fun _ => ⟨0, rfl⟩
  · intro x y he h
    obtain ⟨u, rfl⟩ : ∃ u : ℚ, (u : KB) = x := h X
    obtain ⟨v, rfl⟩ : ∃ v : ℚ, (v : KB) = y := h Y
    have hu : E.On u v := by
      unfold Curve.On at he ⊢
      exact_mod_cast he
    exact ⟨E.affine u v hu, rfl⟩

end Label

variable (E) (A : Type) [CommRing A]

/-- Numerator section y or x. -/
def num : (E.X A).Fn :=
  fun _ P => d.select P.x P.y

/-- Denominator section (vanishes at the origin). -/
def den : (E.X A).Fn := E.sz A ^ d.deg

variable {A}

/-- Linear form for a coordinate label. -/
def lin : Option A → (E.X A).Fn
  | none => d.den E A
  | some a => d.num E A - a • d.den E A

lemma num_mem (A : Type) [CommRing A] :
    d.num E A ∈ (d.deg • E.theta A).sects := by
  cases d
  · exact E.sx_mem A
  · exact E.sy_mem A

lemma den_mem (A : Type) [CommRing A] :
    d.den E A ∈ (d.deg • E.theta A).sects :=
  Line.pow_mem (E.sz_mem A) _

lemma lin_mem (a : Option A) : d.lin E a ∈ (d.deg • E.theta A).sects := by
  cases a
  · exact d.den_mem E A
  · exact Submodule.sub_mem _ (d.num_mem E A)
      (Submodule.smul_of_tower_mem _ _ (d.den_mem E A))

@[simp] lemma lin_none : d.lin E (none : Option A) = d.den E A := rfl
lemma lin_some (a : A) : d.lin E (some a) = d.num E A - a • d.den E A := rfl

@[simp] lemma lin_zero : d.lin E (some (0 : A)) = d.num E A := by simp [lin_some]

section Extend
variable {B : Type} [CommRing B] (φ : A →+* B)

lemma extend_num : (E.X A).extend φ (d.num E A) = d.num E B := rfl
lemma extend_den : (E.X A).extend φ (d.den E A) = d.den E B := by
  rw [den, map_pow, den]
  rfl

end Extend

lemma bpf {R : LR A} (P : E.X A R) :
    IsUnit (d.den E A P) ∨ IsUnit (d.num E A P) := by
  by_cases hu : IsUnit P.z
  · left
    rw [den, Space.Fn.pow_apply]
    exact hu.pow _
  · right
    obtain ⟨hx, he⟩ := P.near hu
    change IsUnit (d.select P.x P.y)
    rwa [he, select_self]

section Eval
variable {E} {F : Type} [Field F]

lemma label_iff [E.Smooth F] (P : E.Point F) (a : Option F) :
    d.label P = a ↔ d.lin E a (R := LR.self F) P.toProj = 0 := by
  refine E.cases ?_ ?_ P
  · cases a
    all_goals simp [lin, den, num, select_self, zero_pow d.pos.ne']
  · intro x y h
    change some (d.select x y) = a ↔ _
    cases a
    all_goals simp [lin, den, num, sub_eq_zero]

end Eval

lemma exists_lin_ne (a : Option KB) :
    ∃ P : E.Point KB, d.lin E a (R := LR.self KB) P.toProj ≠ 0 := by
  cases a with
  | some a =>
    refine ⟨0, ?_⟩
    rw [Ne, ← label_iff, label_zero]
    exact nofun
  | none =>
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (E.b : KB) (by decide : 0 < 2)
    have he : E.On 0 y := by simpa [Curve.On] using hy
    refine ⟨E.affine 0 y he, ?_⟩
    rw [Ne, ← label_iff, label_eq_none]
    exact E.affine_ne_zero 0 y he

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult
