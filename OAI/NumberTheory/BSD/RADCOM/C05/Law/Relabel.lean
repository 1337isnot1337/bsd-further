/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Coupling
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Moment
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Polarize

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open Energy Filter Topology

variable
  {n : ℕ} {l : Filter ℕ} {D E : ℕ → Deck} {G : Labels n D} {H H' : Labels n E} {M : ℕ → ℝ} {β : ℝ}

private theorem expand (A : Palette n) (x : Test n)
    : eval A x = ∑ a, x.vec a * ∑ b, (A x.idx).mat a b * x.vec b := by
  rw [eval, Probe.sq, Form.sq_dot, Form.ev_eq]
  rfl

private theorem eval_moments (h : Bounded l M G) (x : Test n)
    : Deck.Moments l D (fun i s => eval (G i s) x) := by
  simp only [expand]
  refine Deck.moments_sum fun a _ => (Deck.moments_const l D _).mul (Deck.moments_sum fun b _ => ?_)
  refine Deck.Moments.mul ?_ (Deck.moments_const l D _)
  exact fun j => ⟨M j, h j _ _ _⟩

/-- For any lane scores, a coupling controls their correlation with
the error of every evaluation simultaneously. -/
@[expose]
public def Matched (l : Filter ℕ) (G : Labels n D) (H : Labels n E) : Prop :=
  ∃ err : Test n → ℕ → ℝ, (∀ x, Tendsto (err x) l (𝓝 0)) ∧
    ∀ i (f : (D i).α → ℝ), ∃ c : Deck.Coupling (D i) (E i), ∃ a : (D i).α, ∀ x,
      (c.joint.avg fun p => f p.1 * (eval (G i p.1) x - eval (H i p.2) x))
        ≤ 2 * |f a| * err x i

private theorem match_sum
    (h : Bounded l M G) (covary : Covary l β G H) (hm : Matched l G H)
    {m : ℕ} (x : Fin m → Test n) (orth : ∀ a b, link (x a) (x b) = 0) (t : Finset (Fin m))
    : Deck.Match l D E
      (fun i s => ∑ j ∈ t, eval (G i s) (x j))
      (fun i e => ∑ j ∈ t, eval (H i e) (x j)) := by
  obtain ⟨err, herr, witness⟩ := hm
  have err_sum := tendsto_finsetSum t fun j _ => herr (x j)
  rw [Finset.sum_const_zero] at err_sum
  refine Deck.match_of_score (Deck.moments_sum fun j _ => eval_moments h (x j)) ?_ err_sum ?_
  · have lim := tendsto_finsetSum t fun a _ => tendsto_finsetSum t fun b _ => covary (x a) (x b)
    simpa only [sq, Finset.sum_mul_sum, Deck.avg_sum, ← Finset.sum_sub_distrib, orth, mul_zero,
        Finset.sum_const_zero] using lim
  intro i u
  obtain ⟨c, a, bound⟩ := witness i u
  refine ⟨c, a, ?_⟩
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Deck.avg_sum]
  exact Finset.sum_le_sum fun j _ => bound (x j)

private theorem moments
    (h : Bounded l M G) (covary : Covary l β G H) (hm : Matched l G H) (h' : Bounded l M H')
    (tiny : ∀ x, Deck.Tiny l E (fun i e => eval (H' i e) x - eval (H i e) x))
    : Moments l β M G H' where
  lane := h
  step := h'
  covary x y := by
    have er :=
      Deck.cross_compare (tiny x).sub_symm (tiny y).sub_symm (eval_moments h' x).bdd
        (eval_moments h' y).bdd
    simpa only [sub_zero, sub_sub_sub_cancel_left] using (covary x y).sub er
  orth x orth := by
    apply Deck.prod_limit
    intro t _
    refine Deck.Match.compare ?_ (Deck.moments_sum fun j _ => eval_moments h (x j))
      (Deck.moments_sum fun j _ => eval_moments h' (x j)) _
    refine (match_sum h covary hm x orth t).trans ?_
    simp only [← Finset.sum_sub_distrib]
    exact Deck.small_sum fun j _ => tiny (x j)

/-- Loss for recovering a matrix entry as the difference of two quarter-scaled
quadratic evaluations. -/
public def inflate (M : ℕ → ℝ) (j : ℕ) : ℝ := max (max 1 (M j)) (2 ^ j * M j)

public theorem one_le_inflate (M : ℕ → ℝ) (j : ℕ) : 1 ≤ inflate M j :=
  (le_max_left ..).trans (le_max_left ..)

private theorem pair {D : Deck} {j : ℕ} {f g : D.α → ℝ} {m : ℝ}
    (hf : (D.avg fun s => |f s| ^ j) ≤ m) (hg : (D.avg fun s => |g s| ^ j) ≤ m) :
    (D.avg fun s => |f s + g s| ^ j) ≤ 2 ^ j * m := by
  cases j with
  | zero => simpa using hf
  | succ j =>
    have t := mul_le_mul_of_nonneg_left (add_le_add hf hg) (show 0 ≤ (2:ℝ)^j by positivity)
    rw [← Deck.avg_add, ← Deck.avg_const_mul, ← two_mul m, ← mul_assoc, ← pow_succ] at t
    refine le_trans (D.avg_le fun s => ?_) t
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) _).trans
      (add_pow_le (abs_nonneg _) (abs_nonneg _) _)

private def plus (c : kindBlocks) (a b : Fin n) : Test n := ⟨c, Pi.single a 1 + Pi.single b 1⟩
private def minus (c : kindBlocks) (a b : Fin n) : Test n := ⟨c, Pi.single a 1 - Pi.single b 1⟩

private theorem eval_plus (A : Palette n) (c : kindBlocks) (a b : Fin n) :
    eval A (plus c a b) = ((A c).mat a a + (A c).mat a b) + ((A c).mat b a + (A c).mat b b) := by
  rw [eval, plus, Probe.mk_sq, Form.sq_dot, Form.ev_eq]
  simp only [map_add, LinearMap.add_apply, SymMat.ev_single]
  ring

private theorem eval_minus (A : Palette n) (c : kindBlocks) (a b : Fin n) :
    eval A (minus c a b) = ((A c).mat a a + -(A c).mat a b) + (-(A c).mat b a + (A c).mat b b) := by
  rw [eval, minus, Probe.mk_sq, Form.sq_dot, Form.ev_eq]
  simp only [map_sub, LinearMap.sub_apply, SymMat.ev_single]
  ring

/--
Numerical moment comparison. Lane and step matrix labels have an
ordered coupling for every score, and a covariance gain; the lane
law has moment bounds. We can relabel the steps by a mean-square tiny
amount to achieve all the higher orthogonal moment properties and bounds.
The worsening of bounds here is uniform in dimension.
-/
public theorem relabel
    (wpos : ∀ i e, 0 < (E i).w e) (h : Bounded l M G) (covary : Covary l β G H)
    (hm : Matched l G H)
    : ∃ H' : Labels n E,
      Moments l β (inflate M) G H'
        ∧ ∀ x, Deck.Tiny l E (fun i e => eval (H' i e) x - eval (H i e) x) := by
  have single (x : Test n)
      : Deck.Match l D E (fun i s => eval (G i s) x) (fun i e => eval (H i e) x) := by
    simpa only [Finset.sum_singleton] using
      match_sum h covary hm (fun _ : Fin 1 => x) (fun _ _ => link_self _) {0}
  choose f bound tiny using fun x => (single x).exists_label wpos
  let m i e c a b := 1/4 * (f (plus c a b) i e + -f (minus c a b) i e)
  let A : Labels n E := fun i e => ⟨fun c => ⟨
    Matrix.of fun a b => m i e c (min a b) (max a b), by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply, min_comm b a, max_comm b a]⟩⟩
  have t (x : Test n) : Deck.Tiny l E (fun i e => eval (A i e) x - eval (H i e) x) := by
    simp only [expand, ← Finset.sum_sub_distrib, ← mul_sub, ← sub_mul]
    refine Deck.small_sum fun a _ => Deck.Tiny.const_mul _ (Deck.small_sum fun b _ => ?_)
    apply Deck.Tiny.mul_const
    let c := x.idx
    apply ((tiny (plus c (min a b) (max a b))).add
      (tiny (minus c (min a b) (max a b))).neg).const_mul (1/4) |>.congr
    intro i e
    simp only [A, m, Matrix.of_apply, c, eval_plus, eval_minus]
    rcases le_total a b with k | k
    · rw [min_eq_left k, max_eq_right k, (H i e x.idx).isSymm.apply a b]
      ring
    rw [min_eq_right k, max_eq_left k, (H i e x.idx).isSymm.apply a b]
    ring
  refine ⟨A, moments ?_ covary hm ?_ t, t⟩
  · intro j c a b
    filter_upwards [h j c a b] with i hi
    exact (hi.trans (le_max_right ..)).trans (le_max_left ..)
  intro j c x y
  let a := min x y
  let b := max x y
  filter_upwards [h j c a a, h j c a b, h j c b a, h j c b b] with i aa ab ba bb
  refine le_trans ?_ (le_max_right ..)
  change ((E i).avg fun e => |m i e c a b| ^ j) ≤ _
  simp only [m, abs_mul, mul_pow, Deck.avg_const_mul]
  have pp := bound (plus c a b) i j
  have mm := bound (minus c a b) i j
  simp only [eval_plus] at pp
  simp only [eval_minus] at mm
  have p := pp.trans (pair (pair aa ab) (pair ba bb))
  have q := mm.trans (pair (pair aa (by simpa only [abs_neg] using ab))
    (pair (by simpa only [abs_neg] using ba) bb))
  apply le_trans (mul_le_mul_of_nonneg_left (pair p (by simpa only [abs_neg] using q))
    (pow_nonneg (abs_nonneg _) _))
  rw [abs_of_pos (by norm_num), ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

end OAI.NumberTheory.BSD.RADCOM.C05.Law
