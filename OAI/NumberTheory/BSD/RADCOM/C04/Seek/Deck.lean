/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Regression
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Watch
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Bounds
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.BinProof

/-! # Union bounds on usable decks of clusters -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Play
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Real

variable {E : Curve} {g : ℕ} {s : Play E g}

lemma hit_le_peak {deck : Finset (Cluster E g)} {a} (ha : a ∈ s.pool deck) (z) :
    s.hit z a ≤ s.peak deck z :=
  Finset.le_sup ha

lemma Edge.weight_eq {p r i β M y} (e : s.Edge p r i β M y) :
    s.weight p.todo = K s.n s.j i * s.weight r.todo := by
  rw [← e.erase, weight, weight, ← Finset.mul_prod_erase _ _ e.mem, mul_left_comm]

namespace Ready

variable (h : s.Ready)
include h

lemma wp (todo) : 0 < s.weight todo := weight_pos h todo

private lemma prod_one (todo : Finset (Axis g)) :
    1 ≤ ∏ i ∈ todo, K s.n s.j i :=
  Finset.one_le_prod₀ (fun i _ => by lcash only [h.huge, h.g_le, h.K_lo i, h.K_hi i, h.T_lo, h.T_hi, h.N_lo])

lemma q_le (todo) : s.q ≤ s.weight todo := by
  rw [weight]
  lcash only [h.huge, h.g_le, h.qp, h.q_hi, h.T_lo, h.T_hi, h.N_lo, h.bins.price_low, h.prod_one todo]

variable {todo : Finset (Axis g)} {deck : Finset (Cluster E g)}
    (d : s.Usable todo deck)
include d

lemma volume_bound : (s.pool deck).card * s.q ≤ s.weight todo * N s.n ^ (0.001:ℝ) := by
  have x := h.ratio_prod_hi todo
  rw [Finset.prod_div_distrib] at x
  have cnt : (deck.card : ℝ) ≤ ∏ i ∈ todo, (cnt g s.n i : ℝ) := by exact_mod_cast d.many
  rw [weight]
  have a := (div_le_iff₀ (zero_lt_one.trans_le (h.prod_one todo))).mp x
  have b : (deck.card:ℝ) ≤ N s.n ^ (0.0001:ℝ) * ∏ i ∈ todo, K s.n s.j i := cnt.trans a
  have c : (↑(s.pool deck).card:ℝ) ≤ (deck.card:ℝ) * (s.n * (grids g s.n:ℝ)) := by
    exact_mod_cast pool_card (s := s) (deck := deck)
  rw [cast_grids] at c
  have e : (s.n:ℝ)^18 ≤ N s.n ^ (0.0009:ℝ) := by
    have p := h.np
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos h.Np _),
      Real.log_pow, Real.log_rpow h.Np]
    push_cast
    lcash only [(growth h.huge).2, h.huge, (Real.le_log_iff_exp_le h.Np).mpr h.N_lo]
  apply le_trans (mul_le_mul_of_nonneg_right c h.qp.le)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (by positivity)) h.qp.le)
  lcash only [e, h.np, h.Np, h.Tp, h.qp, h.prod_one todo, h.bins.price_low]

variable {z : ℝ} (hz : Window s.n z)
include hz

lemma pool_tail (f : s.A.X) {x : ℝ} (hx : -(s.n:ℝ) ≤ x) (hf : InCap x s.n f) :
    shortfall (s.peak deck z) (s.H f) x ≤ s.weight todo / N s.n ^ 2 := by
  apply (shortfall_sup ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ (s.q / N s.n ^ 3) ?_)
  · rw [nsmul_eq_mul]
    lcash only [h.huge, h.g_le, h.qp, h.q_hi, h.T_lo, h.T_hi, h.N_lo, h.volume_bound d, h.wp todo] unfold [Window]
  · intro a ha
    have small := d.isSmall ha
    exact (shortfall_mono _ _ (h.pred_lower small hf.1)).trans
      (h.regress small ⟨le_trans (anchor_mono hx) hf.1, hf.2⟩ hz)

lemma peak_le : len (s.peak deck z) ≤ s.weight todo * N s.n ^ (0.004:ℝ) := by
  apply (len_sum ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun _ ha => h.hit_le (d.isSmall ha) hz))
  rw [nsmul_eq_mul, ← mul_assoc]
  have := N_pos s.n
  apply (mul_le_mul_of_nonneg_right (h.volume_bound d) (by positivity)).trans_eq
  rw [mul_assoc, ← rpow_add this]
  norm_num

lemma high_tail (f : s.A.X) (hf : InCap 0 1 f)
    (pred : ∀ a ∈ s.pool deck, 1 - slack s.n ≤ s.pred f a) :
    shortfall (s.peak deck z) (s.H f) 1 ≤ s.weight todo * N s.n ^ (-0.28:ℝ) := by
  apply (shortfall_sup ..).trans
  apply le_trans (Finset.sum_le_card_nsmul _ _ _
    (fun a ha => h.high_dev (d.isSmall ha) hf hz (pred a ha)))
  rw [nsmul_eq_mul]
  lcash only [h.huge, h.g_le, h.qp, h.q_hi, h.T_lo, h.T_hi, h.N_lo, h.volume_bound d, h.wp todo] unfold [slack]

omit hz in
private lemma peak_by_bins (z : ℝ) :
    len (s.peak deck z) ≤ deck.card * (s.n * s.price z) := by
  let M (c : Cluster E g) (b : Fin s.n) :=
    ⨆ t : Fin (grids g s.n), s.hit z (s.card c b t)
  have le : s.peak deck z ≤ deck.sup (fun c => Finset.univ.sup (M c)) := by
    apply Finset.sup_le
    intro a ha
    obtain ⟨c,hc,b,t,rfl⟩ := mem_pool.mp ha
    apply Finset.le_sup_of_le hc
    apply Finset.le_sup_of_le (Finset.mem_univ b)
    exact le_iSup (fun t : Fin (grids g s.n) => s.hit z (s.card c b t)) t
  apply (len_mono le).trans
  apply (len_sum ..).trans
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ ?_
  intro c hc
  apply (len_sum ..).trans_eq
  simp [M,h.bins.bin (d.legal c hc)]

lemma peak_finish (e : todo = ∅) :
    len (s.peak deck z) ≤ s.weight todo * (exp (-z) + 1 / N s.n) := by
  have n : deck.card ≤ 1 := by simpa [e] using d.many
  have price : s.price z ≤ s.price 0 * (exp (-z) + 1 / N s.n) := by
    rw [← div_le_iff₀' h.bins.price_pos, ← sub_le_iff_le_add']
    exact (abs_le.mp (h.bins.ratio hz)).2
  apply (h.peak_by_bins d z).trans
  rw [weight,e,Finset.prod_empty,mul_one,mul_assoc]
  apply le_trans (mul_le_of_le_one_left (mul_nonneg h.np.le (len_nonneg _))
    (by exact_mod_cast n))
  exact mul_le_mul_of_nonneg_left price h.np.le

omit d in
lemma finish_gap {p : s.Panel} (good : s.Sound p) (done : p.todo = ∅)
    (pred : ∀ a ∈ s.pool p.deck, 1 - slack s.n ≤ s.pred p.test a)
    (u : ℝ) (hu : 0 ≤ u) :
    s.watch p z u ≤ exp (-z) * (1 - max (1-u) 0) + N s.n ^ (-0.2:ℝ) := by
  let U := s.peak p.deck z
  -- Bound the increase in shortfall from level u to u + 1 in two ways.
  -- The unit interval costs at most len U. Starting at 1 costs at most u * len U
  -- in addition to the shortfall already present at 1.
  have bound : (∫ t in u..u + 1, gap U (s.hcut p.test t)) ≤
      shortfall U (s.H p.test) 1 + len U * min u 1 := by
    rw [mul_min_of_nonneg _ _ (len_nonneg U), ← min_add_add_left, mul_one]
    refine le_min ?_ ((gap_integral_le_len U (s.H p.test) u).trans
      (le_add_of_nonneg_left (shortfall_nonneg ..)))
    apply (shortfall_integral_le U (s.H p.test) (by simp : u ≤ u + 1)).trans
    simpa using shortfall_shift U (s.H p.test) (le_add_of_nonneg_left hu : 1 ≤ u + 1)
  have width : 1 - max (1 - u) 0 = min u 1 := by
    rw [← min_sub_sub_left, sub_sub_cancel, sub_zero]
  rw [watch, div_le_iff₀' (h.wp p.todo), width]
  apply bound.trans
  apply (add_le_add (h.high_tail good.toUsable hz _ good.cap pred)
    (mul_le_mul_of_nonneg_right (h.peak_finish good.toUsable hz done)
      (le_min hu zero_le_one))).trans
  have err : N s.n ^ (-0.28 : ℝ) + min u 1 * (1 / N s.n) ≤ N s.n ^ (-0.2 : ℝ) := by
    apply le_trans (add_le_add le_rfl (mul_le_of_le_one_left
      (one_div_nonneg.mpr h.Np.le) (min_le_right u 1)))
    apply add_le_halves
    · lcash only [h.N_huge]
    · lcash only [h.N_huge]
  have w := h.wp p.todo
  linear_combination s.weight p.todo * err

end Ready
end OAI.NumberTheory.BSD.RADCOM.Find.Play
