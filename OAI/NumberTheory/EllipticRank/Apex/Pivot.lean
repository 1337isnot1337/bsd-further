/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Pivot
open Finset Matrix Real

variable {K ι : Type} [Field K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (p : ι → ℝ)

/-- Weighted sup with weights exp(-p) is at most exp(-t). -/
def Bound (x : ι → K) (t : ℝ) : Prop := ∀ i, v (x i) ≤ exp (p i - t)

variable {v p}

include hv in
lemma Bound.add {x y : ι → K} {t : ℝ} (hx : Bound v p x t) (hy : Bound v p y t) :
    Bound v p (x + y) t :=
  fun i => (hv ..).trans (max_le (hx i) (hy i))

lemma Bound.smul {x : ι → K} {s t : ℝ} (hx : Bound v p x s) {a : K}
    (ha : v a ≤ exp (s - t)) : Bound v p (a • x) t := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_mul ha (hx i) (v.nonneg _) (exp_pos _).le).trans_eq (by
    rw [← exp_add]; congr 1; ring)

variable (v p) [Fintype ι]

private lemma exact_depth {x : ι → K} (hx : x ≠ 0) :
    ∃ t k, Bound v p x t ∧ v (x k) = exp (p k - t) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨k, hk, h⟩ := exists_min_image (univ.filter fun j => x j ≠ 0)
    (fun j => p j - log (v (x j))) ⟨i, by simpa⟩
  refine ⟨p k - log (v (x k)), k, ?_, by rw [sub_sub_cancel, exp_log (v.pos (mem_filter.mp hk).2)]⟩
  intro j
  by_cases hj : x j = 0
  · rw [hj, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (v.pos hj)]
  linarith [h j (mem_filter.mpr ⟨mem_univ _, hj⟩)]

include hv in
/-- Minimize weighted sup on affine space. For nonzero difference
y-z, pick k attaining its weighted sup. Adding a multiple to clear
coordinate k doesn't increase weighted sup. So reduce coordinate count. -/
private lemma optimum (s : Finset ι) (P : (ι → K) → Prop) (ne : ∃ x, P x)
    (nz : ¬ P 0)
    (aff : ∀ x y z (a : K), P x → P y → P z → P (x + a • (y - z)))
    (supp : ∀ x, P x → ∀ i ∉ s, x i = 0) :
    ∃ t x, P x ∧ Bound v p x t ∧ ∀ u y, P y → Bound v p y u → u ≤ t := by
  induction s using strongInductionOn generalizing P with
  | _ s ih =>
    obtain ⟨y, hy⟩ := ne
    by_cases h : ∀ z, P z → y = z
    · obtain ⟨t, k, b, e⟩ := exact_depth v p (show y ≠ 0 from fun e => nz (e ▸ hy))
      refine ⟨t, y, hy, b, fun u z hz bz => ?_⟩
      rw [← h z hz] at bz
      linarith [exp_le_exp.mp (e ▸ bz k)]
    push Not at h
    obtain ⟨z, hz, hn⟩ := h
    obtain ⟨w, k, b, e⟩ := exact_depth v p (sub_ne_zero.mpr hn)
    have pos : 0 < v ((y - z) k) := e.symm ▸ exp_pos _
    have hn' := v.pos_iff.mp pos
    have ks : k ∈ s := by
      by_contra hs
      exact hn' (by rw [Pi.sub_apply, supp y hy k hs, supp z hz k hs, sub_self])
    let a (x : ι → K) := -(x k / (y - z) k)
    let f (x : ι → K) := x + a x • (y - z)
    let Q (x : ι → K) := P x ∧ x k = 0
    have hf x (hx : P x) : Q (f x) :=
      ⟨aff _ _ _ _ hx hy hz, by
        change x k + -(x k / (y - z) k) * (y - z) k = 0
        rw [neg_mul, div_mul_cancel₀ _ hn', add_neg_cancel]⟩
    obtain ⟨t, x, hx, bx, max⟩ := ih (s.erase k) (erase_ssubset ks) Q ⟨_, hf y hy⟩
      (fun h => nz h.1)
      (fun _ _ _ _ X Y Z => ⟨aff _ _ _ _ X.1 Y.1 Z.1, by simp [X.2, Y.2, Z.2]⟩)
      (fun x h i hi => by
        by_cases e : i = k
        · exact e.symm ▸ h.2
        exact supp x h.1 i fun hi' => hi (mem_erase.mpr ⟨e, hi'⟩))
    refine ⟨t, x, hx.1, bx, fun u x' hx' bx' => max _ _ (hf x' hx') (bx'.add hv (b.smul ?_))⟩
    unfold a; rw [AbsoluteValue.map_neg, map_div₀, div_le_iff₀ pos, e, ← exp_add]
    exact (bx' k).trans (exp_le_exp.mpr (by linarith))

variable [DecidableEq ι] {Γ : Type} [LinearOrder Γ]

/-- An integral unimodular matrix, and ordering weights. -/
structure Spin (Γ : Type) where
  A : Matrix ι ι K
  B : Matrix ι ι K
  inv : A * B = 1
  low i j : v (A i j) ≤ 1
  blow i j : v (B i j) ≤ 1
  wt : ι → Γ
  inj : Function.Injective wt

variable {v} (s : Spin (ι := ι) v Γ)

/-- Affine constraints specifying lead position. -/
def Leads (i : ι) (x : ι → K) : Prop := (s.A *ᵥ x) i = 1 ∧ ∀ j, s.wt j < s.wt i → (s.A *ᵥ x) j = 0

lemma leads_col (i : ι) : Leads s i (s.B.col i) := by
  have e (j) : (s.A *ᵥ s.B.col i) j = if j = i then 1 else 0 := by
    change (s.A * s.B) j i = _
    rw [s.inv, Matrix.one_apply]
  exact ⟨by rw [e, ite_eq_left rfl], fun j h => by rw [e, ite_eq_right (ne_of_apply_ne _ h.ne)]⟩

/--
Pivot scores: maximize each outgoing score independently
(`exists_step`) subject to A*C lower unitriangular and weighted sup
bounds on columns of C.
-/
structure Step (q : ι → ℝ) (C : Matrix ι ι K) : Prop where
  leads i : Leads s i (C.col i)
  bound i : Bound v p (C.col i) (q i)
  opt i t x : Leads s i x → Bound v p x t → t ≤ q i

include hv in
lemma exists_step : ∃ q C, Step p s q C := by
  choose q col l b m using fun i =>
    optimum v hv p univ (Leads s i) ⟨_, leads_col s i⟩
      (fun h => by simpa using h.1)
      (by
        intro x y z a X Y Z
        rw [Leads, mulVec_add, mulVec_smul, mulVec_sub]
        exact ⟨by simp [X.1, Y.1, Z.1], fun j h => by simp [X.2 j h, Y.2 j h, Z.2 j h]⟩)
      (by simp)
  exact ⟨q, of (Function.swap col), l, b, m⟩

variable {p s} {q : ι → ℝ} {C : Matrix ι ι K}

lemma Step.diag (h : Step p s q C) (i) : (s.A * C) i i = 1 := (h.leads i).1
lemma Step.tri (h : Step p s q C) (i j) (lt : s.wt i < s.wt j) :
    (s.A * C) i j = 0 := (h.leads j).2 i lt

lemma Step.det (h : Step p s q C) : s.A.det * C.det = 1 := by
  rw [← det_mul, @Matrix.det_of_isLowerTriangular _ _ _ _ _ (.lift' s.wt s.inj) _ (fun i j => h.tri i j)]
  simp [h.diag]

lemma Step.unit (h : Step p s q C) : IsUnit C.det :=
  isUnit_iff_ne_zero.mpr (fun e => by simpa [e] using h.det)

include hv in
/-- Remove the coefficients preceding the first violation all at once.
The remaining vector would beat the optimum at that position. -/
lemma Step.reverse (h : Step p s q C) (z : ι → K) (t : ℝ)
    (hz : Bound v p (C *ᵥ z) t) : Bound v q z t := by
  by_contra bad
  unfold Bound at bad
  push Not at bad
  obtain ⟨j,hj⟩ := bad
  obtain ⟨i,hi,first⟩ := exists_min_image (univ.filter fun i => exp (q i - t) < v (z i))
    s.wt ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have nz := v.pos_iff.mp ((exp_pos _).trans (mem_filter.mp hi).2)
  let y (k) := if s.wt k < s.wt i then -z k else 0
  have b : Bound v p (C *ᵥ y) t := by
    have : Nonempty ι := ⟨i⟩
    intro r
    refine (hv.apply_sum_le_sup univ_nonempty).trans <| sup'_le _ _ fun k _ => ?_
    by_cases a : s.wt k < s.wt i
    · have e : v (z k) ≤ exp (q k - t) := le_of_not_gt fun g => a.not_ge (first k (mem_filter.mpr ⟨mem_univ _,g⟩))
      simpa [y,a,Matrix.col,mul_comm] using (h.bound k).smul (t := t) (a := -z k) (by rwa [v.map_neg]) r
    · simp [y,a,(exp_pos _).le]
  have row (r) (hr : s.wt r ≤ s.wt i) :
      ((s.A * C) *ᵥ (z+y)) r = (s.A * C) r i * z i := by
    rw [mulVec, dotProduct, sum_eq_single_of_mem i (mem_univ i)]
    · simp [y]
    intro k _ ne
    rcases lt_or_gt_of_ne (s.inj.ne ne) with a|a
    · simp [y,a]
    · rw [h.tri _ _ (hr.trans_lt a), zero_mul]
  apply (mem_filter.mp hi).2.not_ge
  rw [← log_le_iff_le_exp (v.pos nz), le_sub_iff_add_le]
  apply h.opt _ _ ((z i)⁻¹ • (C *ᵥ (z+y)))
  · rw [Leads, mulVec_smul, mulVec_mulVec]
    exact ⟨by simp [row i le_rfl, h.diag, nz], fun j hj => by simp [row j hj.le, h.tri j i hj]⟩
  · rw [mulVec_add]
    apply (hz.add hv b).smul
    rw [map_inv₀, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, exp_neg, exp_log (v.pos nz)]

include hv in
private lemma det_bound {M : Matrix ι ι K} (p q : ι → ℝ)
    (h : ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    v M.det ≤ exp (∑ i, p i - ∑ i, q i) := by
  rw [det_apply]
  apply (hv.apply_sum_le_sup univ_nonempty).trans
  apply sup'_le
  intro σ _
  rw [v.map_units_int_smul, v.map_prod, ← Equiv.sum_comp σ p,
    ← sum_sub_distrib, exp_sum]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h ..)

include hv in
private lemma sum_bound {A M : Matrix ι ι K} (lo : ∀ i j, v (A i j) ≤ 1)
    (d : A.det * M.det = 1)
    (b : ∀ i j, v (M i j) ≤ exp (p i - q j)) :
    ∑ i, q i ≤ ∑ i, p i := by
  have b₁ := det_bound hv (M := A) (fun _ => 0) (fun _ => 0) (by simpa)
  have b₂ := mul_le_mul b₁ (det_bound hv p q b) (v.nonneg _) (exp_pos _).le
  rw [← map_mul, d] at b₂
  simpa [one_le_exp_iff] using b₂

include hv in
/-- Determinants: C and inverse have absolute determinant one;
use column bounds forward and back to compare total scores. -/
lemma Step.total (h : Step p s q C) :
    ∑ i, q i = ∑ i, p i := by
  apply le_antisymm
  · exact sum_bound hv s.low h.det (fun i j => h.bound j i)
  have inv := C.mul_nonsing_inv h.unit
  apply sum_bound hv (M := C⁻¹) s.blow
  · calc
      _ = (s.A.det * s.B.det) * (C.det * C⁻¹.det) := by
        linear_combination -s.B.det * C⁻¹.det * h.det
      _ = 1 := by rw [← det_mul, s.inv, ← det_mul, inv, det_one, one_mul]
  intro i j
  refine h.reverse hv (C⁻¹.col j) (p j) ?_ i
  intro k
  change v ((C * C⁻¹) k j) ≤ _
  rw [inv, Matrix.one_apply]
  split
  · subst k; simp
  · rw [map_zero]; exact (exp_pos _).le

lemma Step.min (h : Step p s q C) (a : ℝ) (ha : ∀ i, a ≤ p i) (i) : a ≤ q i :=
  h.opt _ _ _ (leads_col s i) fun j =>
    (s.blow j i).trans (one_le_exp_iff.mpr (sub_nonneg.mpr (ha j)))

include hv in
/-- Pivot the truncated scores instead; outputs dominate
truncated pivot outputs. -/
lemma Step.truncate (h : Step p s q C) (t : ℝ) :
    ∑ i, max (q i) t ≤ ∑ i, max (p i) t := by
  obtain ⟨r, D, g⟩ := exists_step hv (fun i => max (p i) t) s
  rw [← g.total hv]
  refine sum_le_sum fun i _ => max_le (g.opt _ _ _ (h.leads i) ?_)
    (g.min t (fun _ => le_max_right ..) i)
  exact fun j => (h.bound i j).trans (by gcongr; exact le_max_left ..)

/-- A spin sends the admissible scores to themselves (set-wise inclusion). -/
def Stable (u : Set (ι → ℝ)) (s : Spin (ι := ι) v Γ) : Prop := ∀ p q C, Step p s q C → p ∈ u → q ∈ u

/-- If the first row is all ones, every coordinate vector is a candidate at o. -/
private lemma Step.first_lead (h : Step p s q C) (o : ι) (first : ∀ i, s.wt o ≤ s.wt i)
    (ones : ∀ i, s.A o i = 1) (i : ι) : p i ≤ q o := by
  apply h.opt o _ (Pi.single i 1)
  · exact ⟨by simp [ones], fun k lt => (lt.not_ge (first k)).elim⟩
  intro k
  by_cases eq : k = i
  · subst k
    simp
  rw [Pi.single_eq_of_ne eq, map_zero]
  exact (exp_pos _).le

/-- At the last position, the lead constraints force the corresponding
column of the inverse. Its entries bound the score at o. -/
private lemma Step.last_lead (h : Step p s q C) (o : ι) (last : ∀ i, s.wt i ≤ s.wt o) :
    Bound v p (s.B.col o) (q o) := by
  have col : s.A *ᵥ (C.col o) = Pi.single o 1 := by
    ext k
    by_cases eq : k = o
    · subst k
      rw [(h.leads o).1, Pi.single_eq_same]
    rw [(h.leads o).2 _ ((last k).lt_of_ne (s.inj.ne eq)), Pi.single_eq_of_ne eq]
  have eq : C.col o = s.B.col o := by
    simpa [mulVec_mulVec, mul_eq_one_comm.mp s.inv] using congrArg (s.B.mulVec) col
  rw [← eq]
  exact h.bound o

omit [DecidableEq ι] in
/-- Fixed total and a common lower bound also bound each coordinate from above. -/
private lemma compact_slice {u : Set (ι → ℝ)} (cl : IsClosed u) (a c : ℝ) :
    IsCompact ((Set.Ici (fun _ : ι => a) ∩ u) ∩ {x | ∑ i, x i = c}) := by
  let b := a + (c - ∑ _ : ι, a)
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : ι => a) (b := fun _ => b))
    ((isClosed_Ici.inter cl).inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro x ⟨⟨lo, _⟩, total⟩
  refine ⟨lo, fun i => ?_⟩
  have bound : x i - a ≤ ∑ j, (x j - a) :=
    single_le_sum (fun j _ => sub_nonneg.mpr (lo j)) (mem_univ i)
  change ∑ j, x j = c at total
  rw [sum_sub_distrib, total] at bound
  exact sub_le_iff_le_add'.mp bound

omit [DecidableEq ι] in
/-- If coordinate o crosses the threshold m, the truncated sum at the midpoint
is strictly less than the average of the two truncated sums. -/
private lemma midpoint_drop (m : ℝ) (x y : ι → ℝ) (o : ι) (hi : m < x o) (lo : y o < m) :
    ∑ i, max ((x i + y i) / 2) m < ((∑ i, max (x i) m) + ∑ i, max (y i) m) / 2 := by
  rw [← sum_add_distrib, sum_div]
  refine sum_lt_sum (fun i _ => ?_) ⟨o, mem_univ _, ?_⟩
  · apply max_le
    · exact div_le_div_of_nonneg_right (add_le_add (le_max_left ..) (le_max_left ..)) (by norm_num)
    · linarith [le_max_right (x i) m, le_max_right (y i) m]
  · rw [max_eq_left hi.le, max_eq_right lo.le]
    apply max_lt
    · linarith
    · linarith

include hv in
/-- Minimize the sum of scores truncated below at the mean. If a score
falls below the mean minus the loss, the two spins put coordinate o on
opposite sides of the mean. Their midpoint then improves the minimum. -/
theorem two
    {u : Set (ι → ℝ)}
    (cl : IsClosed u) (mid : ∀ p ∈ u, ∀ q ∈ u, (fun i => (p i + q i) / 2) ∈ u) (hp : p ∈ u)
    {G : Type} [LinearOrder G]
    (t : Spin (ι := ι) v G)
    (st : Stable u s) (tt : Stable u t)
    (o : ι) (first : ∀ j, s.wt o ≤ s.wt j) (ones : ∀ j, s.A o j = 1) (last : ∀ j, t.wt j ≤ t.wt o)
    (e : ℝ) (coeff : ∀ j, exp (-e) ≤ v (t.B j o))
    : ∃ r ∈ u, ∀ j, (∑ i, p i) / Fintype.card ι - e ≤ r j := by
  have : Nonempty ι := ⟨o⟩
  let m := (∑ i, p i) / Fintype.card ι
  let a := univ.inf' univ_nonempty p
  let U := (Set.Ici (fun _ : ι => a) ∩ u) ∩ {x | ∑ i, x i = ∑ i, p i}
  have pU : p ∈ U := ⟨⟨fun _ => inf'_le _ (mem_univ _), hp⟩, rfl⟩
  obtain ⟨r, ⟨⟨lower, ru⟩, total⟩, minimal⟩ :=
    (compact_slice cl a (∑ i, p i)).exists_isMinOn ⟨p, pU⟩
      (f := fun x => ∑ i, max (x i) m) (by fun_prop)
  change ∑ i, r i = ∑ i, p i at total
  obtain ⟨x, C, h⟩ := exists_step hv r s
  obtain ⟨y, D, g⟩ := exists_step hv r t
  refine ⟨r, ru, fun j => ?_⟩
  change m - e ≤ r j
  by_contra! low
  have below : y o < m := by
    have le := exp_le_exp.mp ((coeff j).trans (g.last_lead o last j))
    linarith
  have high : m < x o := by
    have loss := exp_le_one_iff.mp ((coeff j).trans (t.blow j o))
    by_contra! upper
    have lt : ∑ i, r i < ∑ _ : ι, m :=
      sum_lt_sum (fun i _ => (h.first_lead o first ones i).trans upper)
        ⟨j, mem_univ _, by linarith⟩
    have card_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    unfold m at lt
    rw [total, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ card_ne] at lt
    exact (lt_irrefl _) lt
  have feasible : (fun i => (x i + y i) / 2) ∈ U := by
    refine ⟨⟨fun i => ?_, mid _ (st _ _ _ h ru) _ (tt _ _ _ g ru)⟩, ?_⟩
    · change a ≤ (x i + y i) / 2
      linarith [h.min a lower i, g.min a lower i]
    · change ∑ i, (x i + y i) / 2 = ∑ i, p i
      rw [← sum_div, sum_add_distrib, h.total hv, g.total hv, total]
      ring
  apply (midpoint_drop m x y o high below).not_ge
  apply le_trans _ (minimal feasible)
  linarith only [h.truncate hv m, g.truncate hv m]

end Pivot
end OAI.NumberTheory.EllipticRank.Apex
