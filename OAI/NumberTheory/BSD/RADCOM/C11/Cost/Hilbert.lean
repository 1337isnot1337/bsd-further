/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

/-!
# Mixed charges in the score Hilbert space

Cells consist of an indicator plus a scalar shift.
In particular they can realize negative indicators
(complement and shift -1).

We charge cells in triples of coefficients forming PSD
matrices. Such triple-charges are dense in all triples of
L² scores: PSD matrices span and any signed indicator
can be reached.

Payments become quadratic polynomials via inner products.
Putting zero cells on the other factors lets us combine any finite
family of charges under one coefficient system. Hence the same density
argument cancels all scores at once in a product inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost
open MeasureTheory Energy
open scoped RealInnerProductSpace

variable {α : Type} [MeasurableSpace α]

structure Cell (α : Type) [MeasurableSpace α] where
  s : Set α
  ms : MeasurableSet s
  c : ℝ

abbrev Room (μ : Measure α) := Lp ℝ 2 μ

variable (μ : Measure α) [IsFiniteMeasure μ]

def unit {s : Set α} (ms : MeasurableSet s) : Room μ := indicatorConstLp 2 ms (measure_ne_top μ _) 1

def Cell.weight (u : Cell α) : Room μ := unit μ u.ms + u.c • unit μ MeasurableSet.univ

theorem unit_rep {s : Set α} (ms : MeasurableSet s) : unit μ ms =ᵐ[μ] s.indicator fun _ => 1 :=
  indicatorConstLp_coeFn

theorem unit_inner {s : Set α} (ms : MeasurableSet s) (f : Room μ)
    : ⟪unit μ ms, f⟫ = ∫ x in s, f x ∂μ :=
  L2.inner_indicatorConstLp_one ..

theorem unit_inner_unit {s t : Set α} (ms : MeasurableSet s) (mt : MeasurableSet t)
    : ⟪unit μ ms, unit μ mt⟫ = μ.real (s ∩ t) := by
  rw [unit, unit, L2.inner_indicatorConstLp_indicatorConstLp, Real.inner_apply]
  simp

theorem Cell.rep (u : Cell α) : u.weight μ =ᵐ[μ] fun x => u.s.indicator (fun _ => 1) x + u.c := by
  refine (Lp.coeFn_add _ _).trans ((unit_rep μ u.ms).add ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [unit_rep μ MeasurableSet.univ] with x hx
  simp [hx]

theorem Cell.indic {s : Set α} (ms : MeasurableSet s) (t : ℝ)
    : ∃ (u : Cell α) (a : ℝ),
      0 ≤ a ∧ indicatorConstLp 2 ms (measure_ne_top μ _) t = a • u.weight μ := by
  -- Move the sign into the cell, using 1_{sᶜ} - 1 = -1_s.
  let u : Cell α := if 0 ≤ t then ⟨s, ms, 0⟩ else ⟨sᶜ, ms.compl, -1⟩
  refine ⟨u, |t|, abs_nonneg _,
    Lp.ext (indicatorConstLp_coeFn.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm))⟩
  filter_upwards [u.rep μ] with x hx
  rw [Pi.smul_apply, hx]
  by_cases ht : 0 ≤ t
  · by_cases h : x ∈ s <;> simp [u, ht, h, abs_of_nonneg ht]
  · by_cases h : x ∈ s <;> simp [u, ht, h, abs_of_neg (lt_of_not_ge ht)]

variable {ι : Type} [Fintype ι]

def put (u : ι → Cell α) (a : ι → ℝ) : Room μ := ∑ i, a i • (u i).weight μ

theorem put_add (u : ι → Cell α) (a b : ι → ℝ) : put μ u (a + b) = put μ u a + put μ u b := by
  simp [put, add_smul, Finset.sum_add_distrib]

theorem put_rep (u : ι → Cell α) (a : ι → ℝ)
    : put μ u a =ᵐ[μ] fun x =>
        (∑ i, (u i).s.indicator (fun _ => a i) x) + ∑ i, a i * (u i).c := by
  unfold put
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have rep (i) := (Lp.coeFn_smul (a i) ((u i).weight μ)).and ((u i).rep μ)
  filter_upwards [Filter.eventually_all.mpr rep] with x hx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hx i).1, Pi.smul_apply, (hx i).2, smul_eq_mul, mul_add]
  by_cases h : x ∈ (u i).s <;> simp [h]

section Reach

private def span : Set (Room μ × Room μ × Room μ) :=
  {T | ∃ (ι : Type) (_ : Fintype ι) (u : ι → Cell α) (a b z : ι → ℝ),
    Coeff a b z ∧ T = (put μ u a, put μ u b, put μ u z)}

private theorem span_add : Set.MapsTo (fun p => p.1 + p.2) (span μ ×ˢ span μ) (span μ) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rcases hx with ⟨j, _, u, a, b, z, h, rfl⟩
  rcases hy with ⟨k, _, u', a', b', z', h', rfl⟩
  refine ⟨
    j ⊕ k,
    inferInstance,
    Sum.elim u u',
    Sum.elim a a',
    Sum.elim b b',
    Sum.elim z z',
    ⟨?_, ?_, ?_⟩,
    ?_
  ⟩
  · rintro (i | i); exact h.left i; exact h'.left i
  · rintro (i | i); exact h.right i; exact h'.right i
  · rintro (i | i); exact h.sq i; exact h'.sq i
  · simp [put, Fintype.sum_sum_type]

private theorem close_add {x y} (hx : x ∈ closure (span μ)) (hy : y ∈ closure (span μ))
    : x + y ∈ closure (span μ) := by
  have h := (span_add μ).closure (by fun_prop)
  rw [closure_prod_eq] at h
  exact h (x := (x, y)) ⟨hx, hy⟩

private theorem close_ray (s t : ℝ) (f : Room μ)
    : (s ^ 2 • f, t ^ 2 • f, (s * t) • f) ∈ closure (span μ) := by
  induction f using Lp.induction (p := 2) (hp_ne_top := by norm_num) with
  | indicatorConst c hs _ =>
    obtain ⟨u, a, ha, e⟩ := Cell.indic μ hs c
    rw [Lp.simpleFunc.coe_indicatorConst, e]
    apply subset_closure
    refine ⟨
      Unit,
      inferInstance,
      fun _ => u,
      fun _ => s ^ 2 * a,
      fun _ => t ^ 2 * a,
      fun _ => (s * t) * a,
      ⟨fun _ => mul_nonneg (sq_nonneg _) ha, fun _ => mul_nonneg (sq_nonneg _) ha, fun _ => ?_⟩,
      ?_
    ⟩
    · exact le_of_eq (by ring)
    · simp [put, mul_smul]
  | add _ _ _ hf hg =>
    simpa only [smul_add] using! close_add μ hf hg
  | isClosed =>
    exact
      isClosed_closure.preimage (f := fun f => (s ^ 2 • f, t ^ 2 • f, (s * t) • f)) (by fun_prop)

private theorem close_span (f g h : Room μ) : (f, g, h) ∈ closure (span μ) := by
  simpa using
    close_add μ (close_add μ (close_ray μ 1 0 (f - h)) (close_ray μ 0 1 (g - h)))
      (close_ray μ 1 1 h)

/-- Use a zero cell outside the given factor. This padding works before
realizing charges as flags, where we only have to check sums in L². -/
private theorem pack {I : Type} [Fintype I] {x : I → Room μ × Room μ × Room μ}
    (h : ∀ i, x i ∈ span μ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : I → ι → Cell α) (a b z : ι → ℝ),
      Coeff a b z ∧ ∀ i, x i = (put μ (u i) a, put μ (u i) b, put μ (u i) z) := by
  classical
  choose J inst u a b z hc hx using h
  let zero : Cell α := ⟨∅, MeasurableSet.empty, 0⟩
  have hz : zero.weight μ = 0 := by
    refine Lp.ext ((zero.rep μ).trans ?_)
    simp [zero]
    exact (Lp.coeFn_zero ℝ 2 μ).symm
  let cells (i : I) (y : Σ i, J i) := if y.1 = i then u y.1 y.2 else zero
  let coeff (a : ∀ i, J i → ℝ) (y : Σ i, J i) := a y.1 y.2
  have eq (a : ∀ i, J i → ℝ) (i : I) :
      put μ (cells i) (coeff a) = put μ (u i) (a i) := by
    rw [put, Fintype.sum_sigma, Fintype.sum_eq_single i]
    · simp [cells, coeff, put]
    · intro j hj
      simp [cells, hj, hz]
  refine ⟨_, inferInstance, cells, coeff a, coeff b, coeff z,
    ⟨fun y => (hc _).left _, fun y => (hc _).right _, fun y => (hc _).sq _⟩, fun i => ?_⟩
  rw [eq, eq, eq, hx]

end Reach

variable {μ}

def bill (l r x y : Room μ) : ℝ := ⟪x,r⟫ + ⟪y,l⟫ + ⟪x,y⟫

def sqHalf (f : Room μ) : ℝ := ⟪f,f⟫ / 2

theorem recover {I : Type} [Fintype I]
    (l r b : I → Room μ) (k e : ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (u : I → ι → Cell α) (a c z : ι → ℝ),
      Coeff a c z
        → e + (∑ i, (bill (l i) (r i) (put μ (u i) a) (put μ (u i) c) -
              k * bill (b i) (b i) (put μ (u i) z) (put μ (u i) z))) ≤
            ∑ i, sqHalf (l i + r i + (put μ (u i) a + put μ (u i) c)))
    : e ≤ ∑ i, (⟪l i,r i⟫ - k * ⟪b i,b i⟫) := by
  have g : closure (Set.univ.pi (fun _ : I => span μ)) ⊆
      {x | e + (∑ i, (bill (l i) (r i) (x i).1 (x i).2.1 -
          k * bill (b i) (b i) (x i).2.2 (x i).2.2)) ≤
        ∑ i, sqHalf (l i + r i + ((x i).1 + (x i).2.1))} := by
    apply closure_minimal
    · intro x hx
      obtain ⟨ι, _, u, a, c, z, hc, eq⟩ := pack μ (fun i => hx i (Set.mem_univ _))
      rw [funext eq]
      exact h u a c z hc
    · unfold bill sqHalf
      exact isClosed_le (by fun_prop) (by fun_prop)
  have t := g (a := fun i => (-l i, -r i, -b i)) (by
    rw [closure_pi_set]
    exact fun _ _ => close_span μ _ _ _)
  have cancel (x y : Room μ) : bill x y (-x) (-y) = -⟪x,y⟫ := by
    simp [bill, inner_neg_left, inner_neg_right, real_inner_comm x y]
  have zero (x y : Room μ) : x + y + (-x + -y) = 0 := by abel
  have neg (x y : ℝ) : -x - -y = -(x - y) := by ring
  simp only [Set.mem_ofPred_eq, cancel, mul_neg, neg, Finset.sum_neg_distrib,
    zero, sqHalf, inner_zero_left, zero_div, Finset.sum_const_zero] at t
  exact sub_nonpos.mp (by simpa only [sub_eq_add_neg] using t)

theorem payment_eq
    {B : Blocks} {v : Dims B} (X Y : Form v)
    (l r : Room μ) (m : ι → Form v) (g : ι → ι → ℝ) (u : ι → Cell α)
    (hx : ∀ i, X.dot (m i) = ⟪(u i).weight μ,l⟫) (hy : ∀ i, Y.dot (m i) = ⟪(u i).weight μ,r⟫)
    (hg : ∀ i j, g i j = ⟪(u i).weight μ,(u j).weight μ⟫)
    (a c : ι → ℝ)
    : payment 0 m g (X, a) (Y, c) = bill l r (put μ u a) (put μ u c) := by
  rw [payment_apply, bill]
  simp only [put, sum_inner]
  simp only [inner_sum]
  simp only [show (0 : Euler v) X Y = 0 from rfl, zero_add, hx, hy, hg, real_inner_smul_left]
  simp only [real_inner_smul_right, mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.C11.Cost
