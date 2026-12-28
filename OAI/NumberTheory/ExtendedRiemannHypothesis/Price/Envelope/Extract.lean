/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
## Multiplicative extraction

Following the finite-shift argument in Andrew Sutherland's FLTspeedrun (ShortFLT9),
minimize the growth bound among orbit functions dominating the given function.
If a bound is nearly optimal, the sum of any finite list of its translates
must nearly attain that bound somewhere. At that point every summand has
small slack. Compactness gives an eigenvector.

Everything in the orbit cone of an eigenvector satisfies the same equation, so we can treat
finitely many shifts one at a time, then use compactness for all of them.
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

lemma shift (h : OrbitCone p q) (z : M) : OrbitCone p (fun y => q (y * z)) :=
  fun a b x y hh => h a b (x * z) (fun i => y i * z) fun t => by
    simpa only [mul_assoc] using hh (z * t)

lemma trans {u : M → ℝ} (h : OrbitCone p q) (h' : OrbitCone q u) : OrbitCone p u :=
  fun a b x y hh => h' a b x y fun t => h.shift t a b x y hh

/-- A finite sum tests several coordinates of one translate at the same time. -/
lemma shifts (h : OrbitCone p q) (s : Finset M) :
    OrbitCone p (fun t => ∑ y ∈ s, q (t * y)) := by
  intro I _ a b x y hh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun z _ => h.shift z a b x y hh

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

/-- A sharp bound on the growth of an orbit gives an eigenvalue of the shift. -/
lemma eigenvector (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q r, OrbitCone p q ∧ q 1 = 1 ∧ (∀ y, q (x * y) = r * q y) ∧
      ∀ b, r < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  classical
  let R : Set ℝ := {a | ∃ v, OrbitCone p v ∧ p ≤ v ∧ ∀ t, v (x * t) ≤ a * v t}
  obtain ⟨C, hC⟩ := hb x
  have ne : R.Nonempty := ⟨C, p, refl p, le_rfl, hC⟩
  have nn : 0 ∈ lowerBounds R := by
    rintro a ⟨v, hv, hp, h⟩
    exact nonneg_of_mul_nonneg_left ((hv.nonneg hn _).trans (h 1))
      ((show 0 < p 1 by simp [hu]).trans_le (hp 1))
  let r := sInf R
  have hr : 0 ≤ r := le_csInf ne nn
  obtain ⟨c, _, hc, lim⟩ := exists_seq_strictAnti_tendsto r
  -- Test all the coordinates of a finite set at once, retaining the identity shift.
  have finite (s : Finset M) :
      ∃ q, OrbitCone p q ∧ q 1 = 1 ∧ ∀ y ∈ s, q (x * y) = r * q y := by
    let Y := insert (1 : M) s
    have test (n : ℕ) : ∃ q, OrbitCone p q ∧ q 1 = 1 ∧
        (∀ y, q (x * y) ≤ c n * q y) ∧
        (r + r - c n) * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q (x * y) := by
      obtain ⟨a, ⟨v, hv, hp, g⟩, ha⟩ := exists_lt_of_csInf_lt ne (hc n)
      let F (t : M) := ∑ y ∈ Y, v (t * y)
      have hF : OrbitCone p F := hv.shifts Y
      have dom : p ≤ F := by
        intro t
        apply (hp t).trans
        simpa [F] using Finset.single_le_sum (s := Y) (f := fun y => v (t * y))
          (fun _ _ => hv.nonneg hn _) (Finset.mem_insert_self 1 s)
      obtain ⟨t, ht⟩ : ∃ t, (r + r - c n) * F t < F (x * t) := by
        by_contra! h
        have hmin : r ≤ r + r - c n := csInf_le ⟨0, nn⟩ ⟨F, hF, dom, h⟩
        linarith [hc n]
      have pos : 0 < v t := by
        by_contra! h
        have van y : v (y * t) = 0 := by
          obtain ⟨b, h'⟩ := hv.bounded hb y
          have e := le_antisymm h (hv.nonneg hn t)
          exact le_antisymm (by simpa [e] using h' t) (hv.nonneg hn _)
        have van' y : v (x * t * y) = 0 := by rw [mul_right_comm, van]
        simp [F, van', mul_comm t, van] at ht
      refine ⟨fun y => (v t)⁻¹ * v (y * t), smul (hv.shift t) (by positivity),
        by simp [pos.ne'], ?_, ?_⟩
      · intro y
        dsimp only
        rw [mul_assoc, mul_left_comm (c n)]
        exact mul_le_mul_of_nonneg_left
          ((g _).trans (mul_le_mul_of_nonneg_right ha.le (hv.nonneg hn _))) (by positivity)
      · rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm (r + r - c n)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [F, mul_comm t, mul_assoc] using ht.le
    choose v hv v1 hi lo using test
    obtain ⟨q, hq, q1, U, _, hU, l⟩ := cluster hn hb atTop hv v1
    have up y := le_of_tendsto_of_tendsto' (l (x * y)) ((lim.mono_left hU).mul (l y))
      (fun n => hi n y)
    have low : r * ∑ y ∈ Y, q y ≤ ∑ y ∈ Y, q (x * y) := by
      simpa using le_of_tendsto_of_tendsto'
        (((lim.mono_left hU).const_sub (r + r)).mul (tendsto_finsetSum Y fun y _ => l y))
        (tendsto_finsetSum Y fun y _ => l (x * y)) lo
    rw [Finset.mul_sum] at low
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Y) (fun y _ => up y)).mp
      (le_antisymm (Finset.sum_le_sum fun y _ => up y) low)
    exact ⟨q, hq, q1, fun y hy => eq y (Finset.mem_insert_of_mem hy)⟩
  choose v hv v1 he using finite
  obtain ⟨q, hq, q1, U, _, hU, l⟩ := cluster hn hb atTop hv v1
  refine ⟨q, r, hq, q1, fun y => ?_, fun b h => ?_⟩
  · apply tendsto_nhds_unique_of_eventuallyEq (l _) ((l y).const_mul r)
    filter_upwards [hU (eventually_ge_atTop {y})] with s hs
    exact he s y (hs (Finset.mem_singleton_self y))
  -- Any larger exponential eventually absorbs the constant of a majorant.
  obtain ⟨a, ha, hab⟩ := exists_lt_of_csInf_lt ne h
  have na := nn ha
  obtain ⟨u, _, hp, g⟩ := ha
  have pos := hr.trans_lt h
  have bound (n : ℕ) : u (x ^ n) ≤ a ^ n * u 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' x, pow_succ' a, mul_assoc]
      exact (g _).trans (mul_le_mul_of_nonneg_left ih na)
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg na pos.le)
    ((div_lt_one pos).mpr hab)).mul_const (u 1)
  filter_upwards [small.eventually_lt_const (by simp : 0 * u 1 < 1)] with n h
  rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos pos n)] at h
  exact (hp _).trans_lt ((bound n).trans_lt h)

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
