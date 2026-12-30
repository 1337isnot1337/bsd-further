/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Photo
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Relabel
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
import OAI.NumberTheory.ShaFiniteness.Direct.Blocks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable {n : ℕ}

theorem eval_pull {v : Dims kindBlocks} (Z : Subst v (jointDims n)) (A : Form v) (x : Test n)
    : eval (Z.pull A) x = (Z.probe x).sq.dot A := by
  rw [eval, Probe.sq, Probe.sq, Form.sq_dot, Form.sq_dot]
  exact SymMat.ev_pull (Z.mat x.idx) (A x.idx) _ _

namespace Photo
variable {v : Dims kindBlocks} {O : Orchard v} (p : Photo O n)

def gray (e : p.chain.ι) : Palette n := p.Z.pull (O.slope p.stage (p.chain.lo e) (p.chain.hi e))

def spread (e : p.chain.ι) (x : Test n) : ℝ :=
  O.spread p.stage (p.chain.lo e) (p.chain.hi e) (p.Z.probe x)

/-- Summation by parts. The largest remaining coefficient lies above the next
coefficient before each step and below it afterwards. Multiply this bound by
the nonpositive difference between cumulative payoff and its cap. -/
private theorem abel {ι : Type} [Fintype ι] [LinearOrder ι]
    (h : Set ι → ℝ) {ε : ℝ} (hb : ∀ s, h s ≤ ε) (h0 : h ∅ = 0) (h1 : h Set.univ = 0)
    {T : ℝ} (u : ι → ℝ) (anti : Antitone u) (small : ∀ i, |u i| ≤ T) (ht : 0 ≤ T) :
    ∑ i, u i * (h (Set.Iic i) - h (Set.Iio i)) ≤ 2 * T * ε := by
  let V (s : Set ι) := insert (-T) (u '' sᶜ)
  let a s := sSup (V s)
  have bd (s) : ∀ v ∈ V s, v ≤ T := by
    rintro _ (rfl | ⟨i, _, rfl⟩)
    · linarith
    exact (abs_le.mp (small i)).2
  have ne (s) : (V s).Nonempty := ⟨_, Or.inl rfl⟩
  have lo (s) : -T ≤ a s := le_csSup ⟨T, bd s⟩ (Or.inl rfl)
  let F s := a s * (h s - ε)
  have tel := OAI.NumberTheory.ShaFiniteness.Blocks.sum_prefix_diff F
  apply le_trans _ tel.le |>.trans
  · have he := h0.symm.trans_le (hb ∅)
    unfold F
    rw [h1, h0]
    have hi : a ∅ ≤ T := csSup_le (ne _) (bd _)
    linear_combination ε * hi + ε * lo Set.univ
  refine Finset.sum_le_sum fun i _ => ?_
  have x : a (Set.Iic i) ≤ u i := by
    apply csSup_le (ne _)
    rintro _ (rfl | ⟨j, hj, rfl⟩)
    · exact (abs_le.mp (small i)).1
    exact anti (lt_of_not_ge hj).le
  have y : u i ≤ a (Set.Iio i) :=
    le_csSup ⟨T, bd _⟩ (Or.inr ⟨i, lt_irrefl _, rfl⟩)
  unfold F
  linear_combination mul_le_mul_of_nonpos_right x (sub_nonpos.mpr (hb (Set.Iic i))) +
    mul_le_mul_of_nonpos_right y (sub_nonpos.mpr (hb (Set.Iio i)))

/-- The two margins of lane-grade increments telescope in opposite directions. -/
private def coupling [LinearOrder O.Lane] : Deck.Coupling p.lane p.step where
  w a e := O.grade (O.r p.stage) (p.chain.hi e) a - O.grade (O.r p.stage) (p.chain.lo e) a
  nonneg a e := sub_nonneg.mpr (p.basic.grade_mono p.basic.toSetup _ (p.chain.le e) a)
  left a := by
    rw [p.chain.telesc (fun U => O.grade (O.r p.stage) U a), p.basic.grade_top p.basic.toSetup]
    simp [Orchard.grade]
  right e := by
    rw [Finset.sum_sub_distrib, p.basic.grade_sum p.basic.toSetup, p.basic.grade_sum p.basic.toSetup]

/-- Order lanes by decreasing score, breaking ties by index. The coupling
is now fixed, independently of the test. For a lane
subset, compare its total degree with its shares of the step slopes.
This difference telescopes into payoffs on the intersections with the chain,
so it is at most the total spread. Its successive increments along the lane
order give the error of the coupling. -/
private theorem matching (c : O.Calls) (f : O.Lane → ℝ) :
    ∃ r : Deck.Coupling p.lane p.step, ∃ a : O.Lane, ∀ x,
      (r.joint.avg fun z => f z.1 * (eval (p.color z.1) x - eval (p.gray z.2) x))
        ≤ 2 * |f a| * (∑ e, p.spread e x) := by
  let b (i : O.Lane) := toLex (-f i, Fintype.equivFin O.Lane i)
  let : LinearOrder O.Lane := LinearOrder.lift' b
    (fun _ _ h => (Fintype.equivFin O.Lane).injective (congrArg (fun z => (ofLex z).2) h))
  have anti : Antitone f := by
    intro i j h
    by_contra! k
    exact not_lt.mpr (show b i ≤ b j from h) (Prod.Lex.left _ _ (neg_lt_neg k))
  have ne : (Finset.univ : Finset O.Lane).Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro h
    have e := p.basic.weight_sum
    rw [h, Finset.sum_empty] at e
    exact zero_ne_one e
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun i => |f i|) ne
  refine ⟨p.coupling, k, ?_⟩
  intro x
  let z := p.Z.probe x
  let g e := z.sq.dot (O.slope p.stage (p.chain.lo e) (p.chain.hi e))
  let m S U := O.r p.stage (U ⊓ O.piece S)
  let h S := z.sq.dot (O.d p.stage (O.piece S)) -
    ∑ e, (m S (p.chain.hi e) - m S (p.chain.lo e)) * g e
  have hb (S) : h S ≤ ∑ e, p.spread e x := by
    let d U := z.sq.dot (O.d p.stage (U ⊓ O.piece S))
    have tel := p.chain.telesc d
    simp only [d, top_inf_eq, bot_inf_eq, p.basic.d_bot, map_zero, sub_zero] at tel
    unfold h
    rw [← tel, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have hf := p.basic.fresh_inf (p.ok e).upper (p.basic.fresh_piece _ S)
    have v := p.basic.d_val (p.ok e).lower hf
    have r := p.basic.r_val p.stage (p.chain.lo e) (p.chain.hi e ⊓ O.piece S)
    rw [← inf_assoc, inf_eq_left.mpr (p.chain.le e)] at v r
    have w := c.pay_le (p.ok e) le_rfl (p.basic.fresh_sup (p.ok e).lower hf)
      le_sup_left (sup_le (p.chain.le e) inf_le_left) (z := z) (t := -g e)
    simp only [Orchard.pay, map_sub] at w
    unfold m
    have q := congrArg z.sq.dot v
    rw [map_add, map_add] at q
    change _ ≤ O.call _ _ _ z (-g e)
    linear_combination w - q + g e * r
  have h0 : h ∅ = 0 := by simp [h, p.basic.piece_empty, p.basic.d_bot, m]
  have h1 : h Set.univ = 0 := by
    simp only [h, m, p.basic.piece_univ, inf_top_eq, sub_eq_zero, g,
      Orchard.slope, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (p.pos _).ne', map_sub]
    simpa [p.basic.d_bot] using (p.chain.telesc (fun U => z.sq.dot (O.d p.stage U))).symm
  refine le_trans (le_of_eq ?_) (abel h hb h0 h1 f anti (fun i => hk i (Finset.mem_univ _))
    (abs_nonneg _))
  rw [Deck.Coupling.avg_joint]
  refine Finset.sum_congr rfl fun a _ => ?_
  have step : O.d p.stage (O.piece (Set.Iic a)) - O.d p.stage (O.piece (Set.Iio a))
      = O.w a • O.g a := by
    have v := p.basic.d_val (p.basic.fresh_piece p.stage {a}) (p.basic.fresh_piece _ (Set.Iio a))
    rw [← p.basic.piece_union, ← p.basic.piece_inter,
      show {a} ∩ Set.Iio a = ∅ by simp, p.basic.piece_empty, p.basic.d_bot, zero_add,
      p.basic.d_piece, Set.singleton_union, show insert a (Set.Iio a) = Set.Iic a from
        Set.ext fun _ => le_iff_eq_or_lt.symm] at v
    exact sub_eq_iff_eq_add.mpr v
  simp_rw [mul_left_comm _ (f a)]
  rw [← Finset.mul_sum]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.coupling.left]
  unfold h
  rw [sub_sub_sub_comm, ← map_sub, step, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (by rw [color, eval_pull]) ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sub_mul, gray, eval_pull]
  exact congrArg (· * g e) (sub_sub_sub_comm ..)

private theorem error (c : O.Calls) (x : Test n) (t : ℝ) (z : p.chain.ι → ℝ)
    : ∑ e, |p.call e x t - p.step.w e * max (t + z e) 0|
      ≤ (∑ e, p.spread e x) + p.step.avg (fun e => |z e - eval (p.gray e) x|) := by
  rw [Deck.avg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  let a := eval (p.gray e) x
  apply (abs_sub_le _ (p.step.w e * max (t + a) 0) _).trans
  apply add_le_add
  · dsimp only [a, gray]
    rw [eval_pull]
    exact c.call_error p.basic (p.ok e) (p.pos e)
  rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg (p.step.nonneg e)]
  apply mul_le_mul_of_nonneg_left _ (p.step.nonneg e)
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [add_sub_add_left_eq_sub])

end Photo

namespace Album

variable {v : ℕ → Dims kindBlocks} {O : ∀ i, Orchard (v i)} (P : Album O n)

def gray : Labels n P.E := fun i => (P i).gray

/-- Criterion for the numerical conclusions, using mixed moments and spread. -/
structure Ready (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ) : Prop where
  bounded : Bounded l M P.G
  covary : Covary l β P.G P.gray
  spread (x : Test n) : Tendsto (fun i => ∑ e, (P i).spread e x) l (𝓝 0)

theorem Ready.finish
    {P : Album O n} {l : Filter ℕ} {β : ℝ} {M : ℕ → ℝ} (h : P.Ready l β M) (c : ∀ i, (O i).Calls)
    : ∃ H, P.Success l β (inflate M) H := by
  have hm : Matched l P.G P.gray :=
    ⟨_, h.spread, fun i => (P i).matching (c i)⟩
  obtain ⟨H, m, t⟩ := relabel (fun i => (P i).pos) h.bounded h.covary hm
  refine ⟨H, m, fun x u => ?_⟩
  have lim := (h.spread x).add (t x).avg_abs_zero
  rw [add_zero] at lim
  exact squeeze_zero
    (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun i => (P i).error (c i) x u (fun e => eval (H i e) x))
    lim

end Album
end OAI.NumberTheory.BSD.RADCOM.C05.Law
