/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open CAT Finset Filter Topology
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
  let a := (𝔼 k ∈ s, F (Y k)) + Fintype.card ι * δ * (1 + A ^ 2)
  have lim : Tendsto (fun t : ℝ => δ * a + t * (1 + V c)) (𝓝[>] 0) (𝓝 (δ * a)) := by
    simpa using (tendsto_const_nhds (x := δ * a)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (α := ℝ) (x := 𝓝 0))).mul_const (1 + V c))
  refine le_of_mul_le_mul_left (ge_of_tendsto lim ?_) hδ
  filter_upwards [(nhdsGT_basis _).mem_of_mem (show (0 : ℝ) < 1 by norm_num)] with t ht
  let u : I := ⟨t, ht.1.le, ht.2.le⟩
  have ht0 := ht.1
  let : Nonempty (ι → X) := ⟨c⟩
  -- Move an approximate minimizer of G a fraction t towards each
  -- sample. Averaging the CAT inequality brings in V c - (1-t) V z.
  obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf G) (sq_pos_of_pos ht0))
  have step (k) :
      G z ≤ (1 - t) * G z + t * (δ * F (Y k) + ∑ i, dist (c i) (Y k i) ^ 2) -
        (1 - t) * t * (∑ i, dist (z i) (Y k i) ^ 2) + t ^ 2 := by
    have d := sum_le_sum (s := univ) (fun i _ => cn (z i) (Y k i) u (c i))
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at d
    refine hz.le.trans (add_le_add_left (ciInf_le bd (fun i => chord (z i) (Y k i) u)) _ |>.trans ?_)
    unfold G
    have h := cv z (Y k) u
    simp only [u] at d h
    linear_combination δ * h + d
  have h := le_expect hs (fun k _ => step k)
  simp only [expect_add_distrib, expect_sub_distrib, expect_const hs, ← mul_expect, expect_sum_comm] at h
  have m : V c ≤ V z + Fintype.card ι * δ ^ 2 := by
    simpa [V, sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => hc i (z i))
  have q : δ * F c ≤ G z + Fintype.card ι * δ ^ 2 * A ^ 2 := by
    have e := sum_le_sum (s := univ) fun i _ =>
      show δ * dist (c i) (z i) * A ≤ dist (c i) (z i) ^ 2 + δ ^ 2 * A ^ 2 by
        nlinarith [sq_nonneg (dist (c i) (z i) - δ * A), sq_nonneg (δ * A)]
    simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at e
    unfold G
    linear_combination δ * move z + e
  have ht1 := sub_nonneg.mpr ht.2.le
  apply le_of_mul_le_mul_left _ ht0
  simp only [a, V, risk] at m ⊢
  linear_combination h + t * q + (1 - t) * t * m + t ^ 2 * (Fintype.card ι) * sq_nonneg δ

open scoped Classical
open Function

/-- At each coordinate the new position is one plus the first output here.
Shared digit u=0 means advance by b. Clip this jump at R. On the other
branches spread position zero over [1,b). The second output makes this
a permutation, so each new position is exactly uniform on [1,R]. -/
private def carry (R b x u : ℕ) : ℕ × ℕ :=
  if u = 0 then (min R (x + b) - 1, x + b - R)
  else if x = 0 then (u - 1, 0)
  else (x - 1, u)

private def undo (R b y v : ℕ) : ℕ × ℕ :=
  if v = 0 then (y + 1 - b, if y + 1 < b then y + 1 else 0)
  else if y + 1 = R then (R + v - b, 0)
  else (y + 1, v)

variable {R b : ℕ}

private lemma carry_uniform (hb : 0 < b) (hR : b ≤ R) (i : ι) (G : (ι → ℕ) → ℝ) :
    (𝔼 k ∈ grid ι R ×ˢ range b, G (update k.1 i (carry R b (k.1 i) k.2).1)) =
      𝔼 y ∈ grid ι R, G y := by
  let lift (f : ℕ → ℕ → ℕ × ℕ) (k : (ι → ℕ) × ℕ) :=
    (update k.1 i (f (k.1 i) k.2).1, (f (k.1 i) k.2).2)
  have e : (𝔼 k ∈ grid ι R ×ˢ range b, G k.1) = 𝔼 y ∈ grid ι R, G y := by
    simp [expect_product, expect_const (nonempty_range_iff.mpr hb.ne')]
  refine Eq.trans ?_ e
  apply expect_nbij' (lift (carry R b)) (lift (undo R b))
  all_goals
    rintro ⟨x, u⟩ h
    simp only [mem_product, mem_grid, mem_range] at h
    have hx := h.1 i
    have hu := h.2
    simp only [mem_product, mem_grid, mem_range, lift, update_self, update_idem,
      Prod.mk.injEq, update_eq_self_iff]
  all_goals constructor
  all_goals
    first
    | intro j
      by_cases hj : j = i
      · subst j; rw [update_self]
        simp only [carry, undo]
        split_ifs <;> try dsimp only at *
        all_goals omega
      · rw [update_of_ne hj]; exact h.1 j
    | simp only [carry, undo]
      split_ifs <;> try dsimp only at *
      all_goals omega

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def shifts (f : Mesh ι X) (x : ι → ℕ) (b : ℕ) (i : ι) := f (x + step i b)

private def move (f : Mesh ι X) (R b : ℕ) (k : (ι → ℕ) × ℕ) (i : ι) :=
  shifts f (update k.1 i (carry R b (k.1 i) k.2).1) 1 i

private lemma carry_dist (hb : 0 < b) (hR : b ≤ R) {M : ℝ} (hM : 0 ≤ M)
    (f : Mesh ι X) (i : ι)
    (stepBound : ∀ y ∈ grid ι R, ∀ n ≤ b, dist (f y) (f (y + step i n)) ≤ M) :
    (𝔼 k ∈ grid ι R ×ˢ range b,
      dist (move f R b k i) (shifts f k.1 (if k.2 = 0 then b else 0) i)) ≤
      3 * M / R := by
  -- Each boundary contribution has probability at most 1/R. For the
  -- upper one we compare the old and new endpoints via the starting site.
  let w (a : ℕ) := if a = 0 then (M : ℝ) else 0
  let v (a : ℕ) := if R ≤ a + b then 2 * M / b else 0
  rw [expect_product]
  have nn := hb.trans_le hR
  apply le_trans (b := 𝔼 y ∈ grid ι R, (w (y i) + v (y i)))
  · apply expect_le_expect
    intro y hy
    have := mem_grid.mp hy i
    have z (u : ℕ) : 0 ≤ w u := by unfold w; split <;> positivity
    apply le_trans (b := 𝔼 u ∈ range b,
      (w (y i) + if u = 0 then (if R ≤ y i + b then 2 * M else 0) else 0))
    · apply expect_le_expect
      intro u hu
      rw [mem_range] at hu
      have p (a : ℕ) : update y i a + step i 1 = update y i (a + 1) := by
        ext j; by_cases h : j=i <;> simp [h, step]
      have q (n : ℕ) : y + step i n = update y i (y i + n) := by
        ext j; by_cases h : j=i <;> simp [h, step]
      simp only [move, shifts, p, q]
      by_cases h : u = 0
      · simp only [h, carry, ↓reduceIte]
        by_cases k : R ≤ y i + b
        · rw [ite_eq_left k, min_eq_left k]
          have aux n hn := stepBound y hy n hn
          simp only [q] at aux
          have h1 := aux (R - y i) (by omega)
          rw [show y i + (R - y i) = R - 1 + 1 by omega, dist_comm] at h1
          linarith only [dist_triangle (f (update y i (R - 1 + 1))) (f y) (f (update y i (y i + b))),
            h1, aux b le_rfl, z (y i)]
        · rw [ite_eq_right k, min_eq_right (by omega), Nat.sub_add_cancel (by omega), dist_self]
          exact add_nonneg (z _) le_rfl
      · by_cases k : y i = 0
        · have aux := stepBound y hy u hu.le
          rw [q, k, zero_add, dist_comm] at aux
          simpa [carry, h, k, w, Nat.sub_add_cancel (show 1 ≤ u by omega),
            show update y i 0 = y by rw [← k, update_eq_self]] using aux
        · simp [carry, h, k, Nat.sub_add_cancel (show 1 ≤ y i by omega), w]
    · rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hb.ne'),
        expect_eq_sum_div_card, sum_ite_eq', card_range, ite_eq_left (mem_range.mpr hb)]
      unfold v; split <;> simp
  rw [expect_reset nn _ i]
  apply expect_le (grid_nonempty nn)
  intro x _
  simp only [update_self, expect_eq_sum_div_card, card_range, sum_add_distrib, w,
    sum_ite_eq', ite_eq_left (mem_range.mpr nn)]
  have he : (range R).filter (fun a => R ≤ a + b) = Ico (R - b) R := by ext; simp; omega
  rw [show (∑ i ∈ range R, v i) = _ from (sum_filter ..).symm, he, sum_const,
    Nat.card_Ico, Nat.sub_sub_self hR, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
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
    have e (w) := carry_uniform hb hR i (fun y => dist w (shifts f y 1 i) ^ 2)
    unfold risk move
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
    have e (u : ℕ) : F (G (y, u)) = if u = 0 then F (shifts f y b) else 0 := by
      by_cases h : u = 0
      · simp [G, h]
      · simp [G, h, show shifts f y 0 = fun _ => f y by ext; simp [shifts, step, Pi.add_def], zero]
    simp_rw [e, expect_eq_sum_div_card, sum_ite_eq', ite_eq_left (mem_range.mpr hb), card_range]
    exact div_le_div_of_nonneg_right (coarse _ hy) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ hA
    simpa only [sum_const, nsmul_eq_mul, card_univ] using sum_le_sum (s := univ)
      (fun i _ => carry_dist hb hR hM f i (stepBound i))

end OAI.NumberTheory.Transcendence.Schanuel.Cube
