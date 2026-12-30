/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open CAT Finset
open scoped unitInterval BigOperators

variable {ι X Ω : Type} [Fintype ι] [MetricSpace X] {s : Finset Ω}

def risk (s : Finset Ω) (Y : Ω → X) (x : X) := 𝔼 k ∈ s, dist x (Y k) ^ 2

/-- A point within δ² of the minimum mean squared distance. Its defining
inequality is unchanged under arbitrary couplings of the sample labels. -/
def Mean (s : Finset Ω) (δ : ℝ) (Y : Ω → X) (c : X) : Prop :=
  ∀ z, risk s Y c ≤ risk s Y z + δ ^ 2

variable {δ A : ℝ}

lemma mean_exists [Nonempty X] (s : Finset Ω) (hδ : 0 < δ) (Y : Ω → X) :
    ∃ c, Mean s δ Y c := by
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (risk s Y)) (sq_pos_of_pos hδ))
  have h : BddBelow (Set.range (risk s Y)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact expect_nonneg fun _ _ => sq_nonneg _⟩
  exact ⟨c, fun z => hc.le.trans (add_le_add_left (ciInf_le h z) _)⟩

/-- If the chord bound holds for every starting value of G, it also holds
at the infimum. Cancelling the positive parameter and taking it to zero
then gives the full correction D. -/
private lemma inf_le_of_chords {Z : Type} [Nonempty Z] {G : Z → ℝ}
    (bd : BddBelow (Set.range G)) {B D : ℝ}
    (h : ∀ (t : I) r, r ∈ Set.range G →
      iInf G ≤ (1 - (t : ℝ)) * r + t * B - (1 - (t : ℝ)) * t * D) :
    iInf G ≤ B - D := by
  have low : iInf G ∈ closure (Set.range G) := csInf_mem_closure (Set.range_nonempty G) bd
  have bound (t : I) (ht : t ∈ Set.Ioi (0 : I)) : iInf G ≤ B - (1 - (t : ℝ)) * D := by
    have step := le_on_closure (h t) continuousOn_const (by fun_prop) low
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) from ht)
    linear_combination step
  have hzero : (0 : I) ∈ closure (Set.Ioi (0 : I)) :=
    isGLB_Ioi.mem_closure ⟨1, zero_lt_one⟩
  simpa using le_on_closure bound continuousOn_const (by fun_prop) hzero

/-- Finite Jensen estimate without a completeness assumption. The perturbation
by a squared distance decouples the cost and its marginal minimizers. -/
lemma jensen [Space X] (hs : s.Nonempty) (hδ : 0 < δ) {Y : Ω → ι → X} {c : ι → X}
    (hc : ∀ i, Mean s δ (fun k => Y k i) (c i))
    (F : (ι → X) → ℝ) (nn : ∀ z, 0 ≤ F z)
    (move : ∀ z, F c ≤ F z + (∑ i, dist (c i) (z i)) * A)
    (cv : ∀ z w (t : I), F (fun i => chord (z i) (w i) t) ≤
      (1 - (t : ℝ)) * F z + t * F w) :
    F c ≤ (𝔼 k ∈ s, F (Y k)) + Fintype.card ι * δ * (1 + A ^ 2) := by
  let G (z : ι → X) := δ * F z + ∑ i, dist (c i) (z i) ^ 2
  let V (z : ι → X) := ∑ i, risk s (fun k => Y k i) (z i)
  have bd : BddBelow (Set.range G) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact add_nonneg (mul_nonneg hδ.le (nn z)) (sum_nonneg fun _ _ => sq_nonneg _)
  letI : Nonempty (ι → X) := ⟨c⟩
  -- Average the chord inequality. The marginal means give a lower bound
  -- for the quadratic correction V z that is independent of z.
  have upper : iInf G ≤ δ * (𝔼 k ∈ s, F (Y k)) + V c - (V c - Fintype.card ι * δ ^ 2) := by
    apply inf_le_of_chords bd
    rintro t _ ⟨z, rfl⟩
    have step (k) :
        iInf G ≤ (1 - (t : ℝ)) * G z + t * G (Y k) -
          (1 - (t : ℝ)) * t * (∑ i, dist (z i) (Y k i) ^ 2) := by
      have d := sum_le_sum (s := univ) (fun i _ => cn (z i) (Y k i) t (c i))
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at d
      refine (ciInf_le bd (fun i => chord (z i) (Y k i) t)).trans ?_
      unfold G
      linear_combination δ * cv z (Y k) t + d
    have avg := le_expect hs (fun k _ => step k)
    simp only [G, expect_add_distrib, expect_sub_distrib, expect_const hs, ← mul_expect,
      expect_sum_comm] at avg
    have m : V c ≤ V z + Fintype.card ι * δ ^ 2 := by
      simpa [V, sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => hc i (z i))
    have coeff := mul_nonneg (unitInterval.one_minus_nonneg t) (unitInterval.nonneg t)
    exact avg.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr m) coeff) _)
  -- The motion bound controls the loss from adding the squared distances.
  have lower : δ * F c - Fintype.card ι * δ ^ 2 * A ^ 2 ≤ iInf G := by
    refine le_ciInf fun z => sub_le_iff_le_add.mpr ?_
    have e := sum_le_sum (s := univ) fun i _ =>
      show δ * dist (c i) (z i) * A ≤ dist (c i) (z i) ^ 2 + δ ^ 2 * A ^ 2 by
        nlinarith [sq_nonneg (dist (c i) (z i) - δ * A), sq_nonneg (δ * A)]
    simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at e
    unfold G
    linear_combination δ * move z + e
  apply le_of_mul_le_mul_left _ hδ
  linear_combination lower + upper

open scoped Classical
open Function

variable {R b : ℕ}

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def shifts (f : Mesh ι X) (x : ι → ℕ) (b : ℕ) (i : ι) := f (x + step i b)

/-- Clip the shared jump at R. On the other branches spread position zero over [1,b). -/
private def jump (R b x u : ℕ) := if u = 0 then min b (R - x) else if x = 0 then u else 0

private def move (f : Mesh ι X) (R b : ℕ) (k : (ι → ℕ) × ℕ) (i : ι) :=
  shifts f k.1 (jump R b (k.1 i) k.2) i

/-- The jump sends a uniform pair to a uniform position in {1, …, R}. -/
private lemma jump_expect (hb : 0 < b) (hR : b ≤ R) (G : ℕ → ℝ) :
    (𝔼 x ∈ range R, 𝔼 u ∈ range b, G (x + jump R b x u)) =
      𝔼 x ∈ range R, G (x + 1) := by
  simp only [expect_eq_sum_div_card, card_range, ← sum_div]
  congr 1
  rw [div_eq_iff (by positivity)]
  obtain ⟨d, rfl : b = d + 1⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨n, hn : R = n + (d + 1)⟩ := Nat.exists_eq_add_of_le' hR
  -- The shared jump visits d + 1 through R - 1 once, then R exactly b times.
  have shared : (∑ x ∈ range R, G (x + min (d + 1) (R - x))) =
      (∑ x ∈ range n, G (d + x + 1)) + ↑(d + 1 : ℕ) * G R := by
    rw [hn, sum_range_add]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      have := mem_range.mp hx
      congr 1
      omega
    · refine (sum_congr rfl (g := fun _ => G (n + (d + 1))) ?_).trans (by simp)
      intro x hx
      have := mem_range.mp hx
      congr 1
      omega
  -- The other d branches leave positive positions fixed. At zero they
  -- supply precisely the missing positions 1 through d.
  simp only [sum_range_succ' _ d, jump, Nat.add_one_ne_zero, ↓reduceIte]
  rw [sum_add_distrib, shared, show R = d + n + 1 by omega,
    sum_range_succ' _ (d + n), sum_range_succ (fun x => G (x + 1))]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, zero_add, sum_const,
    card_range, nsmul_eq_mul, ← mul_sum]
  rw [sum_range_add (fun x => G (x + 1)) d n]
  push_cast
  ring

private lemma carry_uniform (hb : 0 < b) (hR : b ≤ R) (i : ι) (G : (ι → ℕ) → ℝ) :
    (𝔼 k ∈ grid ι R ×ˢ range b, G (k.1 + step i (jump R b (k.1 i) k.2))) =
      𝔼 y ∈ grid ι R, G (y + step i 1) := by
  -- Reset just this coordinate and apply the one-dimensional count.
  rw [expect_product, expect_reset (hb.trans_le hR) _ i]
  conv_rhs => rw [expect_reset (hb.trans_le hR) _ i]
  refine expect_congr rfl fun y _ => ?_
  simp only [update_self, update_add_step]
  exact jump_expect hb hR (fun a => G (update y i a))

private lemma carry_dist (hb : 0 < b) (hR : b ≤ R) {M : ℝ} (hM : 0 ≤ M)
    (f : Mesh ι X) (i : ι)
    (stepBound : ∀ y ∈ grid ι R, ∀ n ≤ b, dist (f y) (f (y + step i n)) ≤ M) :
    (𝔼 k ∈ grid ι R ×ˢ range b,
      dist (move f R b k i) (shifts f k.1 (if k.2 = 0 then b else 0) i)) ≤
      3 * M / R := by
  -- Only the starting face and the final face can contribute. Each has mass 1/R.
  let charge (x u : ℕ) := (if x = 0 then M else 0) +
    if x + jump R b x u = R then 2 * M else 0
  refine (expect_le_expect (g := fun k : (ι → ℕ) × ℕ => charge (k.1 i) k.2) ?_).trans ?_
  · rintro ⟨y, u⟩ h
    obtain ⟨hy, hu⟩ := mem_product.mp h
    simp only [move, charge, jump]
    by_cases h : u = 0
    · simp only [h, ↓reduceIte]
      by_cases k : b ≤ R - y i
      · rw [min_eq_left k, dist_self]
        positivity
      have := mem_grid.mp hy i
      rw [min_eq_right (le_of_not_ge k), Nat.add_sub_of_le this.le, ite_eq_left rfl]
      refine (dist_triangle _ (f y) _).trans ?_
      rw [dist_comm _ (f y), two_mul]
      exact le_add_of_nonneg_of_le (by positivity)
        (add_le_add (stepBound y hy _ (le_of_not_ge k)) (stepBound y hy b le_rfl))
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      by_cases k : y i = 0
      · have hz : step i 0 = 0 := by
          ext j
          simp [step]
        simpa [h, k, shifts, dist_comm, hz] using stepBound y hy u (mem_range.mp hu).le
      · simp [h, k]
  have nn := hb.trans_le hR
  rw [expect_product, expect_reset nn _ i]
  refine expect_le (grid_nonempty nn) fun y _ => ?_
  simp only [update_self, charge, expect_add_distrib, expect_const (nonempty_range_iff.mpr hb.ne')]
  rw [jump_expect hb hR (fun a => if a = R then 2 * M else 0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nn.ne'
  simp [expect_eq_sum_div_card, sum_ite_eq']
  exact le_of_eq (by ring)

/-- A coarse joint cost bound becomes a one-step bound after replacing
each site by a mean over a box of translates. Couple the means so that
the sampled tuple is constant, except for a shared jump of probability
1/b and two thin boundary layers per coordinate. -/
lemma carry_jensen [Space X] (hb : 0 < b) (hR : b ≤ R) {M : ℝ} (hM : 0 ≤ M)
    (hδ : 0 < δ) (f : Mesh ι X) {c : ι → X}
    (hc : ∀ i, Mean (grid ι R) δ (fun y => shifts f y 1 i) (c i))
    (stepBound : ∀ i y, y ∈ grid ι R → ∀ n ≤ b, dist (f y) (f (y + step i n)) ≤ M)
    (F : (ι → X) → ℝ) (nn : ∀ z, 0 ≤ F z) (zero : ∀ z, F (fun _ => z) = 0)
    (hA : 0 ≤ A) (motion : ∀ w z, F w ≤ F z + (∑ i, dist (w i) (z i)) * A)
    (cv : ∀ z w (t : I), F (fun i => chord (z i) (w i) t) ≤
      (1 - (t : ℝ)) * F z + t * F w)
    {C : ℝ} (coarse : ∀ y ∈ grid ι R, F (shifts f y b) ≤ C) :
    F c ≤ C / b + Fintype.card ι * (3 * M / R) * A + Fintype.card ι * δ * (1 + A ^ 2) := by
  have gr := grid_nonempty (ι := ι) (hb.trans_le hR)
  have rg := nonempty_range_iff.mpr hb.ne'
  have m (i) : Mean (grid ι R ×ˢ range b) δ (fun k => move f R b k i) (c i) := by
    intro z
    have e (w) := carry_uniform hb hR i (fun y => dist w (f y) ^ 2)
    unfold risk move shifts
    rw [e, e]
    exact hc i z
  refine (jensen (gr.product rg) hδ (Y := move f R b) m F nn (motion c) cv).trans
    (add_le_add_left ?_ _)
  let G (k : (ι → ℕ) × ℕ) := shifts f k.1 (if k.2 = 0 then b else 0)
  refine (expect_le_expect (fun k _ => motion (move f R b k) (G k))).trans ?_
  rw [expect_add_distrib, ← expect_mul, expect_sum_comm]
  apply add_le_add
  · rw [expect_product]
    refine expect_le gr fun y hy => ?_
    have e : shifts f y 0 = fun _ => f y := by ext; simp [shifts, step, Pi.add_def]
    simp only [G, apply_ite (shifts f y), apply_ite F, e, zero, expect_eq_sum_div_card,
      sum_ite_eq', ite_eq_left (mem_range.mpr hb), card_range]
    exact div_le_div_of_nonneg_right (coarse _ hy) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ hA
    simpa only [sum_const, nsmul_eq_mul, card_univ] using sum_le_sum (s := univ)
      (fun i _ => carry_dist hb hR hM f i (stepBound i))

end OAI.NumberTheory.Transcendence.Schanuel.Cube
