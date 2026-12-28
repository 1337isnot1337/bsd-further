/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Path

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Desk

open Filter

variable {X Y : Plate} {D : Desk X Y}
variable {x x' a : X} {y y' : Y} {J J' K K' : ℝ}

variable [D.Laws]

lemma Good.le_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.q x y J :=
  le_of_tendsto (hx.q_lim hy)
    ((eventually_ge_atTop J).mono fun _ hj => hx.q_anti hy hJ hj)

lemma Good.le_T (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.v x + D.rev.v y ≤ D.T x y J :=
  (hx.le_q hy hJ).trans (hx.q_le_T hy hJ)

lemma Good.err_nonneg (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    0 ≤ D.err x y J :=
  mul_nonneg hJ.le (sub_nonneg.mpr (hx.le_T hy hJ))

lemma Align.v_eq (p : D.Align x y) : D.v x + D.rev.v y = 0 :=
  tendsto_nhds_unique (p.good.T_lim p.rev.good)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (p.T_eq h).symm))

lemma Align.err_eq (p : D.Align x y) (hJ : 0 < J) : D.err x y J = 0 := by
  rw [err, p.v_eq, p.T_eq hJ, sub_zero, mul_zero]

lemma Align.err_le (p : D.Align x y) (hx : D.Control K x)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) : D.err x Y.o J ≤ 48*K := by
  have jp := zero_lt_two.trans_le hJ
  -- Put the two aligned pairs on the diagonal that gets subtracted.
  have h := hx.rect_le (D.control_o hx.one) (D.rev.control_o hx.one) hy hJ
  rw [rect, D.align_o.err_eq jp, p.err_eq jp, sub_zero, sub_zero] at h
  exact (le_add_of_nonneg_right (D.good_o.err_nonneg p.rev.good jp)).trans h

lemma Align.gen (p : D.Align x y) : D.Gen x := by
  obtain ⟨k,hx,hy⟩ := (p.good.control.and p.rev.good.control).exists
  exact ⟨p.good, _, (eventually_ge_atTop 2).mono fun _ => p.err_le hx hy⟩

lemma gen_o (D : Desk X Y) [D.Laws] : D.Gen X.o := D.align_o.gen

/-- If the contraction at the origin factors for every positive separation,
the product inherits the two generators' residual bounds up to a convergent term. -/
lemma Good.gen_of_R_mul {X₁ Y₁ X₂ Y₂ : Plate} {D₁ : Desk X₁ Y₁} {D₂ : Desk X₂ Y₂}
    [D₁.Laws] [D₂.Laws] {a : X₁} {b : X₂}
    (hx : D.Good x) (ha : D₁.Gen a) (hb : D₂.Gen b)
    (prod : ∀ J, 0 < J → D.R x Y.o J = D₁.R a Y₁.o J * D₂.R b Y₂.o J) :
    D.Gen x := by
  -- Expand the product to first order before taking the limit.
  have first (J : ℝ) (hJ : 0 < J) :
      D.T x Y.o J = D₁.T a Y₁.o J * D₂.R b Y₂.o J + D₂.T b Y₂.o J := by
    unfold T
    rw [prod J hJ]
    ring
  have lim := (ha.toGood.T_v.mul (hb.toGood.R_lim D₂.rev.good_o)).add hb.toGood.T_v
  rw [mul_one] at lim
  have hv : D.v x = D₁.v a + D₂.v b :=
    tendsto_nhds_unique_of_eventuallyEq hx.T_v lim
      ((eventually_gt_atTop 0).mono first)
  -- The only extra term in the residual is the product of the first-order terms.
  obtain ⟨C, hC⟩ := ha.bounded
  obtain ⟨E, hE⟩ := hb.bounded
  have cross := ha.toGood.T_v.mul hb.toGood.T_v
  obtain ⟨M, hM⟩ := exists_gt (D₁.v a * D₂.v b)
  refine ⟨hx, C + E + M, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hC, hE, cross.eventually (gt_mem_nhds hM)]
    with J hJ h₁ h₂ h₃
  calc
    D.err x Y.o J = D₁.err a Y₁.o J + D₂.err b Y₂.o J +
        D₁.T a Y₁.o J * D₂.T b Y₂.o J := by
      simp only [err, v_o, hv, first J hJ]
      unfold T
      ring
    _ ≤ C + E + M := add_le_add (add_le_add h₁ h₂) (le_of_lt h₃)

lemma Gen.lift (hx : D.Gen x) (t : ℝ) : D.Gen (X.lift x t) := by
  -- A shift contributes the same factor as a shifted origin.
  refine (hx.toGood.lift t).gen_of_R_mul ((D.align_o.lift t).gen) hx ?_
  intro J hJ
  rw [R_lift_left _ hJ, R_lift_left _ hJ, D.align_o.R_eq hJ, mul_one]

/-- Directed exponential bound on all strikes (not just nonnegative). -/
lemma Align.rawCall_le (p : D.Align x y) (ha : D.Good a) (hJ : 0 < J) (t : ℝ) :
    D.rawCall x a t ≤ J * (Real.exp (-t/J) * D.R a y J) := by
  rw [rawCall, ← Plate.path]
  calc
    _ = D.v (X.path x a t) + D.rev.v y := by rw [← neg_eq_of_add_eq_zero_right p.v_eq]; rfl
    _ ≤ D.T (X.path x a t) y J := (p.good.path ha t).le_T p.rev.good hJ
    _ ≤ _ := by
      have h := p.left.sub_path ha.fair p.right hJ t
      rw [p.R_eq hJ, add_comm, ← sub_le_iff_le_add] at h
      exact mul_le_mul_of_nonneg_left h hJ.le

end OAI.NumberTheory.BSD.RADCOM.Moment.Desk
