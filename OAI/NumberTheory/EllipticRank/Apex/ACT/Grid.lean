/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Apex.Shape

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

/-- Mutable-axis alphabet. -/
abbrev Square (s : Spec ι) (m n : ℕ) := s.axes → Fin m × Fin n

omit [Fintype ι] in
@[simp] lemma card_square (s : Spec ι) (m n : ℕ) :
    Nat.card (Square s m n) = (m*n)^s.axes.card := by
  simp [Square,Nat.card_eq_fintype_card]

/-- Microscopic grid parameters and disjoint batches of columns (resp. rows)
indexed by axis labels. `U`, `V` knot counts on X, Z; `H` extra color
multiplicity; `l`, `m` batch sizes. -/
structure Grid (s : Spec ι) (B : Block G) where
  U : ℕ
  V : ℕ
  H : ℕ
  l : ℕ
  m : ℕ
  col : Square s H V × Fin l ↪ B.I
  row : Square s (H+U) U × Fin m ↪ B.R

/-- Target X/Y rate ratio per slot in the microscopic facets. -/
def Block.load (B : Block G) := (B.Ry/B.Rx)^(dim ι+1)/B.t^dim ι

/-- `yield` tracks the fraction of columns assigned; `size` and `rows`
are the two rectangular shape requirements in `Chunk.Wet`. -/
structure Grid.Good (L : Grid s B) : Prop where
  spec : s.Valid
  block : B.Valid s 1
  v : s.P ≤ L.V
  u : (1+B.t)*L.V ≤ L.U
  yield : 0 < Nat.card B.J →
    (1 - 27*s.q) * Nat.card B.I ≤ (L.H * (L.V : ℝ)) ^ s.axes.card * L.l
  size : Nat.card B.J ≤ s.q^2 * L.l
  rows : 0 < Nat.card B.J → (1+B.load)*L.l ≤ L.m

omit [Fintype ι] in
lemma Spec.Valid.cashbox (g : s.Valid) :
    0 < s.q ∧ s.q ≤ 1/10^6 ∧ 0 < s.h ∧ s.h ≤ s.q ∧
    0 < s.δ ∧ s.δ ≤ s.q*s.h ∧ 1/s.q ≤ s.P :=
  ⟨g.q_pos,g.q_le,g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.P_ge⟩

omit [Fintype ι] in
lemma Spec.Valid.P_big (g : s.Valid) : 10^6 ≤ s.P := by cash [g.cashbox]

omit [Fintype ι] in
lemma Spec.Valid.P_pos (g : s.Valid) : 0 < s.P := lt_of_lt_of_le (by norm_num) g.P_big

/-- Bernoulli's inequality bounds the total loss by the sum of the losses. -/
lemma pow_loss {x q : ℝ} {n : ℕ} (hx : x ≤ 1) (h : n * x ≤ q) :
    1 - q ≤ (1 - x) ^ n := by
  rw [sub_eq_add_neg 1 x]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) n)
  linarith

/-- Divide the volume loss equally among all coordinates, including `none`. -/
def Spec.trim (s : Spec ι) := 1 - s.q / dim ι

lemma Spec.Valid.trim (g : s.Valid) :
    0 < s.trim ∧ s.trim < 1 ∧ 1 - s.q ≤ s.trim ^ dim ι := by
  have hd : 1 ≤ (dim ι : ℝ) := by
    exact_mod_cast (show 1 ≤ dim ι from Fintype.card_pos)
  have hq := g.q_pos
  have small : s.q / dim ι < 1 := by
    rw [div_lt_one (by positivity)]
    exact (g.q_le.trans_lt (by norm_num : (1 : ℝ) / 10 ^ 6 < 1)).trans_le hd
  unfold Spec.trim
  exact ⟨sub_pos.mpr small, sub_lt_self _ (by positivity),
    pow_loss small.le (mul_div_cancel₀ _ (by positivity)).le⟩

namespace Grid

/-- Choose batch sizes given column and row budgets `X`, `Y`, label counts
`D`, `F` and load `b`. -/
lemma round {D F X Y q b : ℝ} {J : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hD : 0 < D) (hF : 0 < F) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : 0 ≤ b)
    (hx : J*D ≤ q^3*X)
    (hy : 0 < J → (1-25*q)*(1+b)*(X/D) ≤ Y/F) :
    ∃ l m : ℕ, D*l ≤ X ∧ F*m ≤ Y ∧
      (0 < J → (1-27*q)*X ≤ D*l) ∧
      J ≤ q^2*l ∧
      (0 < J → (1+b)*l ≤ m) := by
  rcases J.eq_zero_or_pos with rfl | hJ
  · exact ⟨0,0,by simp [hX,hY]⟩
  specialize hy hJ
  rw [← le_div_iff₀ hD,mul_div_assoc] at hx
  simp_rw [← div_le_iff₀' hD,← le_div_iff₀' hD,← le_div_iff₀' hF,mul_div_assoc]
  generalize X/D = x, Y/F = y at *
  let l := ⌊(1-26*q)*x⌋₊
  have : 1 ≤ q*x := by cash
  refine ⟨l,⌈(1+b)*l⌉₊,?_,?_,fun _ => ?_,?_,fun _ => Nat.le_ceil _⟩
  · cash unfold [l]
  · cash [Nat.ceil_lt_add_one (show 0 ≤ (1+b)*l by positivity)] unfold [l]
  · cash unfold [l]
  · cash unfold [l]

/-- Each axis costs at most five powers of `P`. Three more pay for `q⁻³`. -/
lemma columns {P q d X J : ℝ} {n : ℕ}
    (hq : 0 < q) (hP : 1 ≤ P) (hbig : 1 / q ≤ P)
    (hd : 0 ≤ d) (hd' : d ≤ P ^ 5) (hn : n ≤ 12) (hJ : 0 ≤ J)
    (h : P ^ 64 * J * 1 ≤ X) :
    J * d ^ n ≤ q ^ 3 * X := by
  rw [mul_one] at h
  calc
    _ ≤ J * (P ^ 5) ^ n := by gcongr
    _ ≤ (P * q) ^ 3 * (J * (P ^ 5) ^ n) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀ hq).mp hbig))
    _ = q ^ 3 * (P ^ (3 + 5 * n) * J) := by
      rw [pow_add, pow_mul]
      ring
    _ ≤ q ^ 3 * (P ^ 64 * J) := by
      gcongr
      omega
    _ ≤ q ^ 3 * X := by gcongr

/-- Two factors of `1-q` per mutable axis and one from the row supply
give at most 25 factors when `n ≤ 12`. -/
lemma fraction {q T d f : ℝ} {n : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hf : 0 < f) (hn : n ≤ 12)
    (h : (1 - q) ^ 2 * f ≤ T * d) :
    (1 - 25 * q) * f ^ n ≤ (1 - q) * T ^ n * d ^ n := by
  have hq1 : q ≤ 1 := by linarith
  have loss : 1 - 25 * q ≤ (1 - q) ^ (2 * n + 1) := by
    apply pow_loss hq1
    have count : 2 * n + 1 ≤ 25 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) hq.le
  calc
    _ ≤ (1 - q) ^ (2 * n + 1) * f ^ n := mul_le_mul_of_nonneg_right loss (by positivity)
    _ = (1 - q) * ((1 - q) ^ 2 * f) ^ n := by
      rw [pow_succ', pow_mul, mul_assoc, ← mul_pow]
    _ ≤ (1 - q) * (T * d) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (sub_nonneg.mpr hq1)
    _ = _ := by rw [mul_pow, mul_assoc]

lemma rows {q D F X Y b T : ℝ} (hD : 0 < D) (hF : 0 < F)
    (hx : 0 ≤ X) (hb : 0 ≤ b)
    (e : (1-25*q)*F ≤ (1-q)*T*D)
    (h : (1-q)*X*T*(1+b) ≤ Y) :
    (1-25*q)*(1+b)*(X/D) ≤ Y/F := by
  rw [← mul_div_assoc, div_le_div_iff₀ hD hF]
  calc
    _ = ((1-25*q)*F)*(X*(1+b)) := by ring
    _ ≤ ((1-q)*T*D)*(X*(1+b)) := by gcongr
    _ = ((1-q)*X*T*(1+b))*D := by ring
    _ ≤ Y*D := by gcongr

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
