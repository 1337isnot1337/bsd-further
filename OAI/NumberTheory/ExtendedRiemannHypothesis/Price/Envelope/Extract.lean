/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
## Multiplicative extraction

A Perron–Frobenius argument on a commutative monoid. Start with a nonnegative function `p`,
normalized at `1`, whose shifts are bounded by multiples of `p`. We look for a
multiplicative `q` satisfying every linear inequality satisfied by the shifts of `p`.

For one shift by `x`, take the largest `r` with `r * u y ≤ u (x * y)` for some normalized `u`
in the orbit cone. If `c > r`, the series `∑ p (x ^ n * y) / c ^ n` converges, since otherwise its
normalized partial sums would converge to a function feasible for `c`. So `p (x ^ n)` is
eventually less than `c ^ n`. The same series for `u`, normalized, solves the eigenvector
equation up to an error at most `(c - r) * u`, and `c → r` gives an eigenvector.

An eigenvector equation is a pair of linear inequalities, so everything in the orbit cone of an
eigenvector satisfies it too. We can therefore treat finitely many shifts one at a time,
and then use compactness for all of them.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open Filter Topology

variable {M : Type*} [CommMonoid M] {p q : M → ℝ}

/--
`q` satisfies all homogeneous linear inequalities satisfied by
all shifts of `p`.
-/
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) → a * q x ≤ ∑ i, b i * q (y i)

namespace OrbitCone

lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)

lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh

lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh

lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh

lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)

lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp

lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1

lemma trans {u : M → ℝ} (h : OrbitCone p q) (h' : OrbitCone q u) : OrbitCone p u :=
  fun a b x y hh => h' a b x y fun t =>
    h a b (x * t) (fun i => y i * t) fun s => by simpa only [mul_assoc] using hh (t * s)

/-- The orbit cone contains nonnegative combinations of shifts. -/
lemma sum (p : M → ℝ) {J : Type*} (s : Finset J) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (z : J → M) :
    OrbitCone p fun y => ∑ j ∈ s, w j * p (z j * y) := by
  intro I _ a b x y hh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [mul_left_comm _ (w j), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm (z j)] using hh (z j)) (hw j)

lemma smul (h : OrbitCone p q) {c : ℝ} (hc : 0 ≤ c) : OrbitCone p fun y => c * q y := by
  intro I _ a b x y hh
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h a b x y hh) hc

lemma of_tendsto {J : Type*} {l : Filter J} [l.NeBot] {v : J → M → ℝ}
    (hv : ∀ j, OrbitCone p (v j)) (h : ∀ y, Tendsto (v · y) l (𝓝 (q y))) : OrbitCone p q := by
  intro I _ a b x y hh
  exact le_of_tendsto_of_tendsto' ((h x).const_mul a)
    (tendsto_finsetSum _ fun i _ => (h (y i)).const_mul (b i)) fun j => hv j a b x y hh

lemma bounded (h : OrbitCone p q) (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ C, ∀ t, q (x * t) ≤ C * q t := by
  obtain ⟨C, hC⟩ := hb x
  exact ⟨C, fun t => h.le_mul fun s => by simpa only [mul_assoc] using hC (t * s)⟩

/-- Eigenvector equations pass to the orbit cone. -/
lemma eigen (h : OrbitCone p q) {x : M} {r : ℝ} (hp : ∀ y, p (x * y) = r * p y) (y : M) :
    q (x * y) = r * q y := by
  have eq (t) : p (x * y * t) = r * p (y * t) := by rw [mul_assoc, hp]
  apply le_antisymm (h.le_mul fun t => (eq t).le)
  rw [← one_mul (q (x * y))]
  exact h.coeff_le fun t => by rw [one_mul, eq]

/-- The normalized part of the orbit cone is compact. -/
lemma cluster (hn : ∀ x, 0 ≤ p x) (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t)
    {J : Type*} (l : Filter J) [l.NeBot] {v : J → M → ℝ}
    (hv : ∀ j, OrbitCone p (v j)) (h1 : ∀ j, v j 1 = 1) :
    ∃ q, OrbitCone p q ∧ q 1 = 1 ∧ ∃ U : Filter J, U.NeBot ∧ U ≤ l ∧
      ∀ y, Tendsto (v · y) U (𝓝 (q y)) := by
  have lim (y) : ∃ a, Tendsto (v · y) (Ultrafilter.of l) (𝓝 a) := by
    obtain ⟨C, hC⟩ := hb y
    obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
      ((Ultrafilter.of l).map (v · y))
      (mem_map.mpr <| univ_mem' fun j => ⟨nonneg (hv j) hn y, bound (hv j) (h1 j) hC⟩)
    exact ⟨a, ha⟩
  choose q hq using lim
  exact ⟨q, of_tendsto hv hq, tendsto_nhds_unique (hq 1) (by simp [h1]),
    _, inferInstance, Ultrafilter.of_le l, hq⟩

/-- Above every feasible lower bound for the shift, the orbit series converges. -/
lemma summable (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1) (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t)
    {x : M} {c : ℝ} (hc : 0 < c)
    (above : ∀ q, OrbitCone p q → q 1 = 1 → ¬ ∀ y, c * q y ≤ q (x * y)) (y : M) :
    Summable fun n : ℕ => (c ^ n)⁻¹ * p (x ^ n * y) := by
  have pos (n : ℕ) (y) : 0 ≤ (c ^ n)⁻¹ * p (x ^ n * y) := mul_nonneg (by positivity) (hn _)
  suffices h : Summable fun n : ℕ => (c ^ n)⁻¹ * p (x ^ n * 1) by
    obtain ⟨C, hC⟩ := hb y
    refine (h.mul_left C).of_nonneg_of_le (pos · y) fun n => ?_
    rw [mul_left_comm, mul_comm _ y, mul_one]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  by_contra h
  let S (N : ℕ) (y : M) := ∑ n ∈ Finset.range (N + 1), (c ^ n)⁻¹ * p (x ^ n * y)
  have top : Tendsto (S · 1) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg (pos · 1)).mp h).comp (tendsto_add_atTop_nat 1)
  have S_pos (N) : 0 < S N 1 := by
    have := Finset.single_le_sum (fun n _ => pos n 1) (Finset.mem_range.mpr N.succ_pos)
    exact lt_of_lt_of_le (by simp [hu]) this
  -- Shifting a partial sum loses only its first term.
  have step (N y) : c * S N y ≤ S N (x * y) + c * p y := by
    simp only [S]
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ N, mul_add, Finset.mul_sum]
    have eq (n : ℕ) : c * ((c ^ (n + 1))⁻¹ * p (x ^ (n + 1) * y)) =
        (c ^ n)⁻¹ * p (x ^ n * (x * y)) := by
      rw [pow_succ x, mul_assoc (x ^ n), pow_succ c]
      field_simp
    simpa [eq] using pos N (x * y)
  obtain ⟨q, hq, q1, U, _, hU, lim⟩ := cluster hn hb atTop (v := fun N y => (S N 1)⁻¹ * S N y)
    (fun N => smul (sum p (Finset.range (N + 1)) (w := fun n => (c ^ n)⁻¹)
      (fun n => by positivity) (x ^ ·)) (inv_nonneg.mpr (S_pos N).le))
    (fun N => inv_mul_cancel₀ (S_pos N).ne')
  refine above q hq q1 fun y => ?_
  have small := (tendsto_inv_atTop_zero.comp (top.mono_left hU)).mul_const (c * p y)
  have right := (lim (x * y)).add small
  rw [zero_mul, add_zero] at right
  refine le_of_tendsto_of_tendsto' ((lim y).const_mul c) right fun N => ?_
  simpa only [Function.comp_apply, mul_add, mul_left_comm c] using
    mul_le_mul_of_nonneg_left (step N y) (inv_nonneg.mpr (S_pos N).le)

/-- The largest feasible lower bound is an eigenvalue of the shift, and bounds orbit growth. -/
lemma eigenvector (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q r, OrbitCone p q ∧ q 1 = 1 ∧ (∀ y, q (x * y) = r * q y) ∧
      ∀ b, r < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let R : Set ℝ := {r | ∃ u, OrbitCone p u ∧ u 1 = 1 ∧ ∀ y, r * u y ≤ u (x * y)}
  have zero : 0 ∈ R := ⟨p, refl p, hu, fun y => by simpa using hn (x * y)⟩
  have bdd : BddAbove R := by
    obtain ⟨C, hC⟩ := hb x
    refine ⟨C, fun r ⟨u, hu, u1, h⟩ => ?_⟩
    simpa [u1] using (h 1).trans (by simpa using hu.bound u1 hC)
  obtain ⟨r, hr0, ⟨u, pu, u1, lower⟩, max⟩ : ∃ r, 0 ≤ r ∧ r ∈ R ∧ ∀ b ∈ R, b ≤ r := by
    refine ⟨sSup R, le_csSup bdd zero, ?_, fun b hb => le_csSup bdd hb⟩
    obtain ⟨a, _, ha, mem⟩ := exists_seq_tendsto_sSup ⟨0, zero⟩ bdd
    choose v hv v1 h using mem
    obtain ⟨u, hu, u1, U, _, hU, lim⟩ := cluster hn hb atTop hv v1
    exact ⟨u, hu, u1, fun y => le_of_tendsto_of_tendsto' ((ha.mono_left hU).mul (lim y))
      (lim (x * y)) (h · y)⟩
  have conv {v} (hv : OrbitCone p v) (v1 : v 1 = 1) {c} (hc : r < c) :=
    summable (hv.nonneg hn) v1 (hv.bounded hb) (hr0.trans_lt hc)
      fun q hq q1 h => (max c ⟨q, hv.trans hq, q1, h⟩).not_gt hc
  -- The normalized series for `u` at rate `c k` has error at most `(c k - r) * u`.
  obtain ⟨c, _, hc, lim_c⟩ := exists_seq_strictAnti_tendsto r
  have approx (k : ℕ) : ∃ (v : M → ℝ) (t : ℝ), OrbitCone p v ∧ v 1 = 1 ∧ 0 ≤ t ∧ t ≤ c k - r ∧
      ∀ y, v (x * y) = c k * v y - t * u y := by
    have hc := hc k
    generalize c k = c at hc ⊢
    have cp := hr0.trans_lt hc
    have sm := conv pu u1 hc
    let S (y : M) := ∑' n : ℕ, (c ^ n)⁻¹ * u (x ^ n * y)
    have eq (y) : S (x * y) = c * S y - c * u y := by
      simp only [S]
      rw [(sm y).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
      simp only [pow_zero, inv_one, one_mul, add_sub_cancel_left]
      refine tsum_congr fun n => ?_
      rw [pow_succ x, mul_assoc (x ^ n), pow_succ c]
      field_simp
    have hS : OrbitCone p S := pu.trans <| of_tendsto
      (fun N => sum u (Finset.range N) (fun n => by positivity) (x ^ ·))
      fun y => (sm y).hasSum.tendsto_sum_nat
    have S1 : c ≤ (c - r) * S 1 := by
      have : r * S 1 ≤ S (x * 1) := by
        simp only [S, ← tsum_mul_left]
        refine (sm 1).mul_left r |>.tsum_le_tsum (fun n => ?_) (sm (x * 1))
        rw [mul_left_comm, mul_left_comm _ x]
        exact mul_le_mul_of_nonneg_left (lower _) (by positivity)
      have := eq 1
      simp only [u1, mul_one] at *
      linarith
    have Sp : 0 < S 1 := pos_of_mul_pos_right (cp.trans_le S1) (sub_nonneg.mpr hc.le)
    refine ⟨fun y => (S 1)⁻¹ * S y, (S 1)⁻¹ * c, smul hS (inv_nonneg.mpr Sp.le),
      inv_mul_cancel₀ Sp.ne', by positivity, (inv_mul_le_iff₀ Sp).mpr (by linarith), fun y => ?_⟩
    simp only [eq]
    ring
  choose v t hv v1 t0 tr eq using approx
  obtain ⟨q, hq, q1, U, _, hU, lim⟩ := cluster hn hb atTop hv v1
  have hc := lim_c.mono_left hU
  have ht : Tendsto t U (𝓝 0) := squeeze_zero t0 tr (by simpa using hc.sub_const r)
  refine ⟨q, r, hq, q1, fun y => tendsto_nhds_unique (lim (x * y)) ?_, fun b hb => ?_⟩
  · simpa [eq] using (hc.mul (lim y)).sub (ht.mul_const (u y))
  · filter_upwards [(conv (refl p) hu hb 1).tendsto_atTop_zero.eventually_lt_const one_pos] with n h
    rwa [mul_one, inv_mul_lt_iff₀ (pow_pos (hr0.trans_lt hb) n), mul_one] at h

/--
Multiplicative extraction from a function via its orbit cone,
preserving growth at one target.
-/
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1) (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M)
    : ∃ q : M →* ℝ, OrbitCone p q ∧ ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  classical
  obtain ⟨u, r, (pu : OrbitCone p u), u1, hr, growth⟩ := eigenvector hn hu hb x
  have finite (s : Finset M) : ∃ q, OrbitCone u q ∧ q 1 = 1 ∧
      ∀ y ∈ s, ∀ z, q (y * z) = q y * q z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨u, refl u, u1, by simp⟩
    | @insert y s _ ih =>
      obtain ⟨v, (hv : OrbitCone u v), v1, mul⟩ := ih
      have pv : OrbitCone p v := pu.trans hv
      obtain ⟨q, c, (hq : OrbitCone v q), q1, eq, _⟩ :=
        eigenvector (pv.nonneg hn) v1 (pv.bounded hb) y
      have value {a c} (h : ∀ z, q (a * z) = c * q z) (z) : q (a * z) = q a * q z := by
        rw [h, ← mul_one a, h, q1, mul_one]
      refine ⟨q, hv.trans hq, q1, fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact value eq
      · exact value (hq.eigen (mul a ha))
  choose v hv v1 mul using finite
  obtain ⟨q, hq, q1, U, _, hU, lim⟩ := cluster (pu.nonneg hn) (pu.bounded hb) atTop hv v1
  refine ⟨⟨⟨q, q1⟩, fun y z => ?_⟩, pu.trans hq, ?_⟩
  · refine tendsto_nhds_unique (lim (y * z)) (((lim y).mul (lim z)).congr' ?_)
    filter_upwards [hU (eventually_ge_atTop {y})] with s hs
    exact (mul s y (Finset.singleton_subset_iff.mp hs) z).symm
  · have : q x = r := by simpa [q1] using hq.eigen hr 1
    simpa [this] using growth

end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
