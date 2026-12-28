/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Iterate

/-! Smooth box prices by Kirszbraun extension. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Euc

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Box

open Finset

variable {n b : ℕ}

lemma two_cells {ι : Type} [Fintype ι] [DecidableEq ι] (a : ℝ) (x y : ι) :
    (∑ i : ι, dist (if i = x then a else 0) (if i = y then a else 0) ^ 2)
      = if x ≠ y then 2 * a ^ 2 else 0 := by
  by_cases e : x = y
  · simp [e]
  rw [← sum_subset (subset_univ {x, y})]
  · simp [e, Ne.symm e, two_mul]
  · intro i _ hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp [hi.1, hi.2]

/-- Coordinates for one-hot symbols and word spikes. -/
abbrev Pins (n b : ℕ) := (Fin n × Symbol b) ⊕ Word n b

/-- Ambient space of the spiked placement. -/
abbrev Wheel (n b : ℕ) := EuclideanSpace ℝ (Pins n b)

/-- Placement by concatenated one-hot symbols plus orthogonal spike per word. -/
def loc (c t : ℝ) (x : Word n b) : Wheel n b :=
  WithLp.toLp 2
    (Sum.elim
      (fun ij => if ij.2 = x ij.1 then Real.sqrt (c / 2) else 0)
      (fun i => if i = x then t else 0))

lemma loc_sq {c : ℝ} (c0 : 0 ≤ c) (t : ℝ) (x y : Word n b) :
    dist (loc c t x) (loc c t y) ^ 2 = c * H x y + if x ≠ y then 2 * t ^ 2 else 0 := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [loc, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr, two_cells,
    Real.sq_sqrt (by positivity : 0 ≤ c / 2)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, H, hammingDist]
  ring

lemma loc_one (c : ℝ) (x : Word n b) : dist (loc c 1 x) (loc c 0 x) = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_sum_type]
  simp [loc]

variable [Laws]

/-- Transfer to a smooth price: distances dominated by spiked placement; extend to unspiked
sites by Kirsz. -/
lemma polish (p : Price ℚ (Word n b)) {A : ℝ}
    (hop_cap : ∀ x y, hop p x y ≤ A ^ 2 / n * H x y + 1) :
    ∃ q : Price ℚ (Word n b), Smooth A q ∧
      ∀ x y, p.d x y ≤ q.d x y + 2 := by
  let c := A ^ 2 / n
  have c0 : 0 ≤ c := by unfold c; positivity
  let f : Word n b ⊕ Word n b → Wheel n b := Sum.elim (loc c 1) (loc c 0)
  have cap (x y) : p.d x y ≤ dist (f (.inl x)) (f (.inl y)) := by
    by_cases e : x = y
    · rw [e, d_self]; exact dist_nonneg
    apply le_of_sq_le_sq _ dist_nonneg
    apply (hop_cap x y).trans
    simp only [f, Sum.elim_inl, loc_sq c0, ite_eq_left e]
    exact add_le_add le_rfl (by norm_num)
  obtain ⟨q, d, h⟩ := kirsz p f Sum.inl Sum.inl_injective cap
  refine ⟨q.pull Sum.inr, fun x y => ?_, fun x y => ?_⟩
  · rw [hop, Price.d_pull]
    apply (pow_le_pow_left₀ (d_nn ..) (h ..) 2).trans
    simp [f, loc_sq c0, c]
  · have ok x : q.d (.inl x) (.inr x) ≤ 1 := (h ..).trans_eq (loc_one c x)
    rw [Price.d_pull, ← d]
    linarith [d_rect q (.inl x) (.inr x) (.inr y) (.inl y),
      d_comm q (.inr y) (.inl y), ok x, ok y]

omit [Laws] in
lemma walk (r m : ℕ) (x y : Word n b) (cover : H x y ≤ r * m)
    {P : ℕ → Word n b → Prop} (base : P 0 x)
    (step : ∀ i z, P i z → ∀ a : Ports n b m, P (i + 1) (z + a.val)) :
    P r y := by
  rw [← add_neg_cancel_left x y, H_step] at cover
  obtain ⟨a, small, sum⟩ := partition (-x + y) r m cover
  have path (s : Finset (Fin r)) : P s.card (x + ∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi, sum_insert hi, add_comm (a i), ← add_assoc]
      exact step _ _ ih ⟨_, small i⟩
  simpa [sum] using path univ

/-- With j full blocks of differing symbols, at most one more hop is needed.
The excess square j(j+2) is paid for by the j blocks, since j ≤ r. -/
lemma prepay (r m : ℕ) (p : Price ℚ (Word (r * m) b)) (rp : 0 < r) (mp : 0 < m)
    (step : ∀ x (a : Ports (r * m) b m), p.d x (x + a.val) ≤ 1) (x y) :
    hop p x y ≤ ((r : ℝ) + 1) ^ 2 / (r * m : ℕ) * H x y + 1 := by
  let j := H x y / m
  have hj : j ≤ r := (Nat.div_le_div_right (max_h x y)).trans_eq (Nat.mul_div_cancel r mp)
  have cover : H x y ≤ (j+1)*m := by
    rw [Nat.succ_mul]
    exact (Nat.lt_div_mul_add mp).le
  have diam : p.d x y ≤ ((j+1 : ℕ) : ℝ) :=
    walk _ _ x y cover (P := fun i z => p.d x z ≤ i)
      (by simp [d_self]) (fun _ z hz a => by
        rw [Nat.cast_add, Nat.cast_one]
        exact (d_tri p x z _).trans (add_le_add hz (step z a)))
  have h : ((j : ℝ) + 2) * (j * m) ≤ ((r : ℝ) + 2) * H x y := by
    exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hj 2) (Nat.div_mul_le_self (H x y) m)
  apply (pow_le_pow_left₀ (d_nn ..) diam 2).trans
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r), Nat.cast_nonneg (α := ℝ) (H x y)]

end Box
end OAI.NumberTheory.HeckeWeil.Flats.Euc
