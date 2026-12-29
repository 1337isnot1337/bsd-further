/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Steps

/-! Elementary facts for parsing input expressions. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic.Op

open OAI.NumberTheory.RankCircuits.Growth

abbrev Strict (K : Type*) [Field K] [LinearOrder K] := IsStrictOrderedRing K

variable (k : Kit)

-- Reference operations for recognizing terms and building subexpressions.
abbrev add : k.K → k.K → k.K := HAdd.hAdd
abbrev sub : k.K → k.K → k.K := HSub.hSub
abbrev neg : k.K → k.K := Neg.neg
abbrev mul : k.K → k.K → k.K := HMul.hMul
abbrev inv : k.K → k.K := Inv.inv
abbrev div : k.K → k.K → k.K := HDiv.hDiv
abbrev pow : k.K → Nat → k.K := HPow.hPow
abbrev zpow : k.K → Int → k.K := HPow.hPow
abbrev sup : k.K → k.K → k.K := max
abbrev inf : k.K → k.K → k.K := min
abbrev absolute : k.K → k.K := abs
abbrev natCast : Nat → k.K := Nat.cast
abbrev natural (p : Nat) : k.K := OfNat.ofNat (p + 2)
abbrev zero : k.K := 0
abbrev one : k.K := 1
abbrev nsmul : Nat → k.K → k.K := HSMul.hSMul

abbrev le : k.K → k.K → Prop := LE.le
abbrev lt : k.K → k.K → Prop := LT.lt
abbrev ge : k.K → k.K → Prop := GE.ge
abbrev gt : k.K → k.K → Prop := GT.gt
abbrev cmp : k.K → k.K → k.K → Prop := Grow

variable (x y : k.K)

theorem subRow : (x - y) + y = x := sub_add_cancel _ _
theorem negRow : -x + x = 0 := neg_add_cancel _
theorem divRow : x * y⁻¹ = x / y := (div_eq_mul_inv _ _).symm

theorem powZero : x ^ (0 : Nat) = 1 := pow_zero _
theorem powOne : x ^ (1 : Nat) = x := pow_one _
theorem powSplit (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := (pow_add _ _ _).symm

theorem zpowNat (n : Nat) : x ^ (Int.ofNat n) = x ^ n := zpow_natCast _ _
theorem zpowNeg (n : Nat) : x ^ (Int.negSucc n) = (x ^ (n + 1))⁻¹ := zpow_negSucc _ _

theorem powTwo : x * x = x ^ (2 : Nat) := (pow_two _).symm

-- Exact rational scaling.
theorem castRow (n : Nat) : (1 : Nat) • (n : k.K) = n • (1 : k.K) := by
  rw [one_nsmul, nsmul_one]

theorem oneRow : (1 : Nat) • (1 : k.K) = (1 : Nat) • (1 : k.K) := rfl

theorem zeroRow : (1 : Nat) • (0 : k.K) = (0 : Nat) • (1 : k.K) := by simp

theorem nsmulRow (n : Nat) : (1 : Nat) • (n • x) = n • x := one_nsmul _

theorem scalePos (n m : Nat) (h : (n + 1) • x = (m + 1) • (1 : k.K)) : ¬ x ≤ 0 := by
  rw [not_le, ← nsmul_pos_iff (Nat.succ_ne_zero n), h]
  exact nsmul_pos zero_lt_one (Nat.succ_ne_zero m)

theorem scaleZero (n : Nat) (h : (n + 1) • x = (0 : Nat) • (1 : k.K)) : x = 0 := by
  rw [zero_nsmul] at h
  exact (nsmul_eq_zero_iff_right (Nat.succ_ne_zero n)).mp h

theorem aliasEq (h : x = y) : (1 : Nat) • x = (1 : Nat) • y := by rw [h]

theorem scaleMul (z : k.K) (n m : Nat) (e : x * y = z) (h : n • x = m • (1 : k.K))
    : n • z = m • y := by
  have hy := congrArg (AddMonoidHom.mulRight y) h
  rw [map_nsmul, map_nsmul] at hy
  simpa only [AddMonoidHom.mulRight_apply, e, one_mul] using hy

theorem flipMul (z : k.K) (e : x * y = z) : y * x = z := (mul_comm ..).trans e

theorem chain (n m p q : Nat) (e : n • x = m • y) (h : p • y = q • (1 : k.K))
    : (n * p) • x = (m * q) • (1 : k.K) := by
  calc
    (n * p) • x = p • (m • y) := by rw [mul_nsmul, e]
    _ = m • (p • y) := nsmul_left_comm y m p
    _ = (m * q) • (1 : k.K) := by rw [h, mul_nsmul']

theorem scaleInv (n m : Nat) (h : (n + 1) • x = (m + 1) • (1 : k.K))
    : (m + 1) • x⁻¹ = (n + 1) • (1 : k.K) := by
  have hx := lt_of_not_ge (scalePos k x n m h)
  exact (scaleMul k x x⁻¹ 1 (n + 1) (m + 1) (mul_inv_cancel₀ hx.ne') h).symm

theorem invZero (h : x = 0) : (1 : Nat) • x⁻¹ = (0 : Nat) • (1 : k.K) := by simp [h]

-- Comparisons via differences.
theorem eqSub : (x = y) ↔ x - y = 0 := sub_eq_zero.symm
theorem eqZero : ((0 : k.K) = x) ↔ x = 0 := eq_comm

theorem leSub : x ≤ y ↔ x - y ≤ 0 := sub_nonpos.symm

theorem ltNot : x < y ↔ ¬ y ≤ x := not_le.symm

-- Max/min via nonnegative, mutually exclusive slacks.
theorem maxX : 0 ≤ max x y - x := sub_nonneg.mpr (le_max_left ..)
theorem maxY : 0 ≤ max x y - y := sub_nonneg.mpr (le_max_right ..)
theorem minX : 0 ≤ x - min x y := sub_nonneg.mpr (min_le_left ..)
theorem minY : 0 ≤ y - min x y := sub_nonneg.mpr (min_le_right ..)
theorem maxComp (h : max x y - x ≠ 0) : max x y - y = 0 := by
  rw [sub_ne_zero] at h
  exact sub_eq_zero.mpr ((max_choice x y).resolve_left h)

theorem minComp (h : x - min x y ≠ 0) : y - min x y = 0 := by
  rw [sub_ne_zero] at h
  exact sub_eq_zero.mpr ((min_choice x y).resolve_left h.symm).symm

variable (p q : Prop)
theorem orElim (h : p ∨ q) (n : ¬p) : q := h.resolve_left n

theorem impLeft (h : ¬p) : p → q := fun x => (h x).elim
theorem impRight (h : q) : p → q := fun _ => h
theorem impApp (h : p → q) (x : p) : q := h x

theorem iffPos (h : p) (g : q) : p ↔ q := ⟨fun _ => g, fun _ => h⟩
theorem iffNeg (h : ¬p) (g : ¬q) : p ↔ q := ⟨impLeft p q h, impLeft q p g⟩

end OAI.NumberTheory.RankCircuits.Tropic.Op
