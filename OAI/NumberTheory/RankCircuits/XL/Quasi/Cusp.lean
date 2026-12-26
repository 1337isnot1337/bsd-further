/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Schedule
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre

/-!
# Multiplicity at the cusp from a rational anomaly

At z = 6Ji/π the S-transformation adds exactly -1/J to E₂. Clearing
denominators yields another integral series. At its first possible q-degree
the coefficient is a nonzero polynomial in J. Choose a large integer J
avoiding its roots. The first term then dominates the tail, whereas an
excessive order at the original cusp would make the value at S z smaller.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries Filter Real OAI.NumberTheory.Transcendence.Exponential.ME
  _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

/-- Remove the indicated term (possibly zero). Reserve two powers of n+2 for
the telescoping majorant, so the remaining constant is exactly one. -/
private lemma tail {s : ZSer} {D : ℕ} (hs : Growth s D)
    {q z a : ℂ} {y A : ℝ} (hq : ‖q‖ ≤ exp (-y)) (k : ℕ)
    (hz : HasSum (fun n => coeff n (castS s) * q ^ n) z)
    (lo : ∀ n, (coeff n (castS s) * q ^ n) ≠ (if n = k then a else 0) →
      (if n = k then a else 0) = 0 ∧ ((D : ℝ) + 2) * log (n + 2) + A ≤ n * y) :
    ‖z - a‖ ≤ exp (-A) := by
  let b (n : ℕ) := exp (-A) / (n + 1)
  apply le_of_tendsto (hz.sub (hasSum_ite_eq k a)).tendsto_sum_nat.norm
  refine Eventually.of_forall fun m => (norm_sum_le ..).trans
    ((Finset.sum_le_sum (g := fun n => b n - b (n + 1)) ?_).trans ?_)
  · intro n _
    have e : b n - b (n + 1) = exp (-A) / (((n : ℝ) + 1) * (n + 2)) := by
      unfold b
      push_cast
      field_simp
      ring
    rw [e]
    by_cases h : coeff n (castS s) * q ^ n = (if n = k then a else 0)
    · rw [h, sub_self, norm_zero]; positivity
    obtain ⟨eq, h⟩ := lo n h
    rw [eq, sub_zero, norm_mul, norm_pow, coeff_castS, Complex.norm_intCast]
    have hn : |((coeff n s : ℤ) : ℝ)| ≤ ((n : ℝ) + 2) ^ D := by exact_mod_cast hs n
    refine (mul_le_mul hn (pow_le_pow_left₀ (norm_nonneg _) hq _) (by positivity)
      (by positivity)).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ ((n : ℝ) + 2) ^ D * exp (-y) ^ n * ((n + 2) * (n + 2)) := by gcongr; linarith
      _ = exp ((D + 2) * log (n + 2) - n * y) := by
        rw [exp_sub, add_mul (D : ℝ), exp_add, exp_nat_mul, exp_log (by positivity),
          two_mul, exp_add, exp_log (by positivity), exp_nat_mul, exp_neg, inv_pow]
        ring
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  · rw [Finset.sum_range_sub']
    simp only [b, Nat.cast_zero, zero_add, div_one]
    exact sub_le_self _ (by positivity)

/-- Compare expansions at S z and z. A cubic cutoff suffices when J dominates
D log J. Integrality enters only in the lower bound for the leading term. -/
private lemma squeeze {s t : ZSer} {D k : ℕ} (hs : Growth s D) (ht : Growth t D)
    (hk : k ≤ D) (ho : order t = ↑k) {J : ℝ} (hJ : (D + 2 : ℝ) * 100 ≤ J)
    (hl : (D + 2 : ℝ) * (2 * log J) ≤ J)
    {q r z w : ℂ} (hq : ‖q‖ ≤ exp (-(1 / J))) (hr : ‖r‖ = exp (-(12 * J)))
    (hz : HasSum (fun n => coeff n (castS s) * q ^ n) z)
    (hw : HasSum (fun n => coeff n (castS t) * r ^ n) w)
    (le : ‖w‖ ≤ ‖z‖) {N : ℕ} (hN : J ^ 3 ≤ N) : order s < ↑N := by
  by_contra! h
  have large : 200 ≤ J := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have pos : 0 < J := by linarith
  have hk' : (k : ℝ) ≤ D := by exact_mod_cast hk
  let A : ℝ := 12 * J * k + 2
  have growth (n : ℕ) : ((D : ℝ) + 2) * log (n + 2) ≤ J + (n + 2) / (100 * J) := by
    have u := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 2) / J ^ 2 by positivity)
    rw [log_div (by positivity) (by positivity), log_pow] at u
    norm_num at u
    calc
      _ ≤ ((D : ℝ) + 2) * (2 * log J + (n + 2) / J ^ 2) := by gcongr; linarith
      _ ≤ _ := by
        rw [mul_add]
        refine add_le_add hl ?_
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hJ (show 0 ≤ (n : ℝ) + 2 by positivity)]
  have upper : ‖z‖ ≤ exp (-A) := by
    rw [← sub_zero z]
    refine tail hs hq 0 hz fun n hn => ⟨by simp, ?_⟩
    have hn' : N ≤ n := le_of_not_gt fun lt => hn (by
      simp [coeff_castS, coeff_of_lt_order n ((ENat.natCast_lt_natCast.mpr lt).trans_le h)])
    have big : J ^ 3 ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn')
    have a : A ≤ J ^ 2 / 4 := by
      unfold A
      nlinarith [mul_le_mul_of_nonneg_left hk' pos.le, mul_le_mul_of_nonneg_left hJ pos.le]
    refine (add_le_add (growth n) a).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left large (sq_nonneg J), pow_le_pow_left₀ (by norm_num) large 2]
  let a := coeff k (castS t) * r ^ k
  have near : ‖w - a‖ ≤ exp (-A) := by
    refine tail ht hr.le k hw fun n hn => ?_
    have e : k < n := by
      rcases lt_trichotomy n k with h | rfl | h
      · exact False.elim (hn (by simp [coeff_castS, (order_eq_nat.mp ho).2 _ h, h.ne]))
      · exact False.elim (hn (by simp [a]))
      exact h
    have en : (k : ℝ) + 1 ≤ n := by exact_mod_cast e
    have b : ((n : ℝ) + 2) / (100 * J) ≤ n + 2 :=
      div_le_self (by positivity) (by linarith)
    refine ⟨ite_eq_right e.ne',
      (add_le_add_left ((growth n).trans (add_le_add_right b J)) A).trans ?_⟩
    unfold A
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - k - 1 by linarith) (show 0 ≤ 12 * J - 1 by linarith)]
  have main : exp 2 * exp (-A) ≤ ‖a‖ := by
    unfold a A
    rw [norm_mul, norm_pow, hr, ← exp_nat_mul, ← exp_add,
      show 2 + -(12 * J * k + 2) = k * -(12 * J) by ring, coeff_castS, Complex.norm_intCast]
    exact le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast Int.one_le_abs (order_eq_nat.mp ho).1)
  rw [norm_sub_rev] at near
  have := main.trans ((norm_le_norm_add_norm_sub' a w).trans (add_le_add (le.trans upper) near))
  nlinarith [mul_pos (exp_pos (-A)) (show 0 < exp 2 - 2 by linarith [add_one_le_exp (2 : ℝ)])]

namespace Pack

variable {p : Pack} {v w B D d : ℕ}

private def clear (p : Pack) (B J : ℕ) (A : ZSer) :=
  ∑ x ∈ p.s, (J:ZSer) ^ (B - x.i) * (p.c x * A ^ x.i) * tower ^ x.j * disc ^ x.k

/-- Factor out the minimum power of the discriminant. Its residual constant
term is a polynomial in J of degree at most B. The highest anomaly power
contributes a unique term of lowest J - degree. -/
private lemma choose_shift (base : ∀ x ∈ p.s, x.base = B)
    (hd : ∀ x ∈ p.s, x.l = d) (L : ℕ) :
    ∃ J k : ℕ, L ≤ J ∧ J ≤ L + B ∧ k ≤ B ∧
      order (p.clear B J (J * anomaly - 1)) = ↑k := by
  obtain ⟨z, hz, mn⟩ := Finset.exists_min_image p.s Quad.k p.ne
  let s := p.s.filter fun x => x.k = z.k
  have sub : s ⊆ p.s := Finset.filter_subset ..
  have ib : ∀ x ∈ p.s, x.i ≤ B := fun x hx => by
    rw [← base x hx, Quad.base]; omega
  let P (x : Quad) := Polynomial.X ^ (B - x.i) *
    (Polynomial.C (p.c x) * (Polynomial.X - 1) ^ x.i)
  have nz : ∑ x ∈ s, P x ≠ 0 := by
    obtain ⟨x, hx, mx⟩ := Finset.exists_max_image s Quad.i
      ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
    intro h
    have e := congrArg (fun p : Polynomial ℤ => p.coeff (B - x.i)) h
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem x hx] at e
    · simp [P, Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero,
        p.nz x (sub hx)] at e
    intro y hy ne
    have lt : y.i < x.i := by
      refine (mx y hy).lt_of_ne fun eq => ne ?_
      have ek := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm
      have eb := (base _ (sub hy)).trans (base _ (sub hx)).symm
      unfold Quad.base at eb
      exact Quad.ext eq (by omega) ek ((hd _ (sub hy)).trans (hd _ (sub hx)).symm)
    unfold P
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by have := ib x (sub hx); omega)]
  let j (i : Fin (B + 1)) := L + i.val
  obtain ⟨i, hi⟩ : ∃ i, (∑ x ∈ s, P x).eval (j i : ℤ) ≠ 0 := by
    by_contra! h
    apply nz
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i => (j i : ℤ)) (fun a b e => Fin.ext (by simpa [j] using e)) h ?_
    rw [Fintype.card_fin, Nat.lt_succ_iff]
    refine Polynomial.natDegree_sum_le_of_forall_le s P (fun x hx => ?_)
    unfold P
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_pow]
    refine (Nat.add_le_add_left Polynomial.natDegree_mul_le _).trans ?_
    have e : (Polynomial.X - (1:Polynomial ℤ)).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
    simp [Polynomial.natDegree_pow, e, Nat.sub_add_cancel (ib x (sub hx))]
  refine ⟨j i, z.k, Nat.le_add_right .., Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) L,
    by rw [← base z hz, Quad.base]; omega, ?_⟩
  let g (x : Quad) := (j i:ZSer) ^ (B - x.i) * (p.c x * (j i * anomaly - 1) ^ x.i) *
    tower ^ x.j * disc ^ (x.k - z.k)
  have e : constantCoeff (∑ x ∈ p.s, g x) = (∑ x ∈ s, P x).eval (j i : ℤ) := by
    rw [map_sum, Polynomial.eval_finsetSum, ← Finset.sum_subset sub]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [g, P, (Finset.mem_filter.mp hx).2, tower, a4, anomaly, eisCoeff]
    · intro x hx hn
      have lt : z.k < x.k := (mn x hx).lt_of_ne fun e => hn (Finset.mem_filter.mpr ⟨hx, e.symm⟩)
      simp [g, disc, tower, a4, a6, eisCoeff, zero_pow (Nat.sub_pos_of_lt lt).ne']
  have o : order (∑ x ∈ p.s, g x) = ↑(0 : ℕ) :=
    order_eq_nat.mpr ⟨by rw [coeff_zero_eq_constantCoeff, e]; exact hi, by simp⟩
  have fact : p.clear B (j i) (j i * anomaly - 1) = (∑ x ∈ p.s, g x) * disc ^ z.k := by
    rw [clear, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by
      unfold g
      rw [mul_assoc _ (disc ^ _), ← pow_add, Nat.sub_add_cancel (mn x hx)]
  rw [fact, order_mul, o, order_pow, order_disc]
  simp

open Gauge
variable {g : Gauge} {h : ℕ}

private lemma growth_pow {f : ZSer} (a : Growth f D) (n : ℕ) :
    Growth (f ^ n) ((D + 1) * n) := by
  induction n with
  | zero => simpa using Growth.one
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ, ← add_assoc]
    exact ih.mul a

private lemma bound (fit : g.Fits h) (ha : g.Anchor h)
    (base : ∀ x ∈ p.s, x.base = B) (bd : B ≤ tab h)
    (sub : p.s ⊆ cube (side h)) (hc : ∀ x ∈ p.s, |p.c x| ≤ 2 ^ side h)
    (J : ℕ) (hj : J ≤ 2 ^ h) {A : ZSer} (hA : Growth A (2 * h + 1)) :
    Growth (p.clear B J A) (cuspGrowth h) := by
  have card := (Finset.card_le_card sub).trans (show (cube (side h)).card ≤ 2 ^ h by
    simpa [card_cube] using fit.bits)
  have jt : Growth (J:ZSer) h := by
    simpa [zsmul_eq_mul] using Growth.one.smul (c := J) (d := h) (by exact_mod_cast hj)
  let t := (2 * h + 2) * tab h
  refine (Growth.sum (e := t * 4 + side h + 3) card _ (fun x hx => ?_)).mono
    (by unfold t cuspGrowth; omega)
  have b := (base _ hx).trans_le bd
  unfold Quad.base at b
  have mul {m n : ℕ} (a : m ≤ 2 * h + 2) (c : n ≤ tab h) : m * n ≤ t := Nat.mul_le_mul a c
  rw [← zsmul_eq_mul]
  refine (((((growth_pow jt (B - x.i)).mono (mul (by omega) (by omega))).mul
    (((growth_pow hA x.i).mono (mul (by omega) (by omega))).smul (hc x hx))).mul
    ((growth_pow ha.second.growth x.j).mono (mul (by omega) (by omega)))).mul
    ((growth_pow ha.third.growth x.k).mono (mul (by omega) (by omega)))).mono (by omega)

open UpperHalfPlane ModularForm EisensteinSeries ModularGroup Modular
open scoped MatrixGroups

private def value (p : Pack) (B J : ℕ) (A : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ x ∈ p.s, (J : ℂ) ^ (B - x.i) * (p.c x * A z ^ x.i) *
    (E₄ z ^ 3) ^ x.j * (E₄ z ^ 3 - E₆ z ^ 2) ^ x.k

private lemma expansion (p : Pack) (B J : ℕ) {A : ZSer} {a : ℍ → ℂ}
    (ha : Shows 1 (castS A) a) : Shows 1 (castS (p.clear B J A)) (p.value B J a) := by
  have int (c : ℤ) : Shows 1 c (fun _ => c) := by
    simpa [Int.cast_smul_eq_zsmul, zsmul_eq_mul] using! (Shows.one 1).smul (c : ℂ)
  have jt : Shows 1 J (fun _ => J) := by simpa using int J
  intro z
  rw [clear, map_sum, value]
  have h := fun x => (jt.pow (B - x.i)).mul ((int (p.c x)).mul (ha.pow x.i))
  have t := shows_e4.pow 3
  have u := t.sub (shows_e6.pow 2)
  simpa only [disc, tower, map_sub, map_mul, map_natCast, map_intCast, map_pow, cast_a4,
    cast_a6, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Finset.sum_mul, map_sum] using
    hasSum_sum (s := p.s) fun x _ => (((h x).mul (t.pow x.j)).mul (u.pow x.k)) z

/-- Inverting z gives J ^ B F(S z) = z ^ B G(z) by homogeneity. -/
private lemma invert (base : ∀ x ∈ p.s, x.base = B) (J : ℕ) (z : ℍ)
    (hz : (z : ℂ) = (6 * J / π : ℝ) * Complex.I)
    (hj : 0 < J) :
    ‖p.value B J (fun t => J * E2 t - 1) z‖ ≤ ‖p.value B 1 E2 (S • z)‖ := by
  have j : (J : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I,
      mul_one, le_div_iff₀ pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left pi_le_four (Nat.cast_nonneg (α := ℝ) J)]
  have modular (k : ℕ) (f : ModularForm 𝒮ℒ k) : f (S • z) = (z : ℂ) ^ k * f z := by
    have e := congrFun (modular_slash f S) z
    rw [SL_slash_apply, denom_S, zpow_neg, zpow_natCast] at e
    rw [← e]
    field_simp [UpperHalfPlane.ne_zero z]
  have e : J * E2 (S • z) = (z : ℂ) ^ 2 * (J * E2 z - 1) := by
    have b := E2_slash S z
    rw [SL_slash_apply, denom_S, zpow_neg, zpow_ofNat] at b
    rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 (UpperHalfPlane.ne_zero z)) (E2 (S • z)), b]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    norm_num [S]
    field_simp [UpperHalfPlane.ne_zero z]
    rw [hz]
    push_cast
    field_simp
    ring_nf
  have e' : (J : ℂ) ^ B * p.value B 1 E2 (S • z) =
      (z : ℂ) ^ B * p.value B J (fun t => J * E2 t - 1) z := by
    rw [value, value, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have i : x.i ≤ B := by rw [← base x hx, Quad.base]; omega
    rw [show (J : ℂ) ^ B = J ^ (B - x.i) * (J : ℂ) ^ x.i by rw [←pow_add, Nat.sub_add_cancel i],
      modular 4 E₄, modular 6 E₆, ← base x hx, Quad.base, pow_add, pow_add,
      pow_mul, pow_mul, pow_mul, Nat.cast_one, one_pow, mul_pow, mul_pow, mul_pow,
      show ((z : ℂ) ^ 4) ^ 3 = (z : ℂ) ^ 12 by ring, show ((z : ℂ) ^ 6) ^ 2 = (z : ℂ) ^ 12 by ring,
      ← mul_sub, mul_pow]
    have ce := congrArg (· ^ x.i) e
    rw [mul_pow, mul_pow _ (_ - _) ] at ce
    linear_combination (J : ℂ) ^ (2 * x.i + 12 * x.j + 12 * x.k - x.i) * p.c x *
      ((z : ℂ) ^ 12) ^ x.j * (E₄ z ^ 3) ^ x.j * ((z : ℂ) ^ 12) ^ x.k *
      (E₄ z ^ 3 - E₆ z ^ 2) ^ x.k * ce
  apply le_of_mul_le_mul_left _ (pow_pos (lt_of_lt_of_le (by positivity) j) B)
  rw [← norm_pow, ← norm_mul, ← e', norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
  gcongr

private lemma radii (J : ℕ) (z : ℍ) (hz : (z : ℂ) = (6 * J / π : ℝ) * Complex.I)
    (hj : 0 < J) :
    ‖qmap (S • z : ℍ)‖ ≤ exp (-(1 / (J : ℝ))) ∧ ‖qmap z‖ = exp (-(12 * J)) := by
  have pos : 0 < 6 * (J : ℝ) / π := by positivity
  simp only [qmap, Function.Periodic.norm_qParam, modular_S_smul, coe_mk, hz,
    Complex.inv_im, Complex.neg_im, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_I, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    neg_neg, div_one, exp_le_exp, exp_eq_exp]
  constructor
  · field_simp
    nlinarith [two_le_pi]
  · field_simp
    norm_num

/-- The order bound needed for the bounded - height relation supplied by capacity.
The original schedule leaves room for any power of H below 100. -/
lemma fixed_order_bound (fit : g.Fits h) (ha : g.Anchor h)
    (hw : p.Homog v w) (bd : w ≤ tab h)
    (sub : p.s ⊆ cube (side h)) (hc : ∀ x ∈ p.s, |p.c x| ≤ 2 ^ side h)
    (hd : ∀ x ∈ p.s, x.l = d) : order (p.eval 1) < ↑(boost h ^ 3 : ℕ) := by
  let B := w - v * d
  have base : ∀ x ∈ p.s, x.base = B := fun x hx => by
    have e := hw x hx
    rw [Quad.wt, hd x hx] at e
    unfold B; omega
  have bt : B ≤ tab h := (Nat.sub_le ..).trans bd
  have hp : 0 < h := by
    by_contra! h0
    simpa [Nat.eq_zero_of_le_zero h0, boost] using fit.cost
  have bt' : B ≤ cuspGrowth h := by
    have := Nat.le_mul_of_pos_left (tab h) (show 0 < 2 * h + 2 by omega)
    unfold cuspGrowth; omega
  obtain ⟨J, k, low, hi, hk, ho⟩ := choose_shift base hd ((cuspGrowth h + 2) * (100 * h))
  have hi' : J ≤ boost h := hi.trans ((Nat.add_le_add_left bt _).trans fit.shift.le)
  have size : J ≤ 2 ^ h := by
    refine hi'.trans (le_trans ?_ fit.bits)
    rw [boost, side, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  have hj : 0 < J := lt_of_lt_of_le (by positivity) low
  have large : (cuspGrowth h + 2 : ℝ) * 100 ≤ J := by
    exact_mod_cast (Nat.mul_le_mul_left _ (show 100 ≤ 100 * h by omega)).trans low
  have logJ : (cuspGrowth h + 2 : ℝ) * (2 * log J) ≤ J := by
    have b : log J ≤ 24 * h := by
      have u := log_le_log (show 0 < (J : ℝ) by positivity)
        (show (J : ℝ) ≤ (h : ℝ) ^ 24 by exact_mod_cast hi')
      rw [log_pow] at u
      norm_num at u
      linarith [log_le_sub_one_of_pos (show (0 : ℝ) < h by positivity)]
    refine le_trans ?_ (show (cuspGrowth h + 2 : ℝ) * (100 * h) ≤ J by exact_mod_cast low)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let z : ℍ := ⟨(6 * J / π : ℝ) * Complex.I, by simp; positivity⟩
  have e : p.eval 1 = p.clear B 1 anomaly := by simp [eval, term, Quad.term, clear, mul_assoc]
  rw [e]
  have gr := bound fit ha base bt sub hc
  have gj : Growth (J * anomaly - 1) (2 * h + 1) := by
    have a := ha.first.growth.smul (c := J) (d := h) (by exact_mod_cast size)
    simpa [two_mul, zsmul_eq_mul] using a.sub (Growth.one.mono (Nat.zero_le _))
  have an : Shows 1 (castS anomaly) E2 := cast_anomaly.symm ▸ shows_e2
  have shift : Shows 1 (castS (J * anomaly - 1)) (fun t => J * E2 t - 1) := by
    simpa [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using!
      ((an.smul (J : ℂ)).sub (Shows.one 1))
  obtain ⟨u, l⟩ := radii J z rfl hj
  exact squeeze (gr 1 (one_le_pow₀ (by decide)) (ha.first.growth.mono (by omega)))
    (gr J size gj) (hk.trans bt') ho large logJ u l
    (p.expansion B 1 an (S • z)) (p.expansion B J shift z) (invert base J z rfl hj)
    (by exact_mod_cast Nat.pow_le_pow_left hi' 3)

end Pack
end OAI.NumberTheory.RankCircuits.XL.Quasi
