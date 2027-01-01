/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

noncomputable section

open Filter Set Topology MeasureTheory Real
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST.Density

local instance : LinearOrder Nat.Primes := inferInstanceAs (LinearOrder {n : ℕ // n.Prime})

/-- Primes at whose log times the subgroup realizes an integral trace. -/
@[expose] public def admissible {G : QGroup} (H : Subgroup (Z G)) : Set Nat.Primes :=
  {p | ∃ z ∈ H, Z.t z = logPrime p ∧ ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a}

/-- The reciprocal sum over the selected primes diverges. -/
@[expose] public def large (P : Set Nat.Primes) : Prop :=
  ¬ Summable (P.indicator (fun p : Nat.Primes => (1 : ℝ) / p.val))

public lemma large_of_cofinite {P : Set Nat.Primes} (h : ∀ᶠ p in cofinite, p ∈ P) :
    large P := by
  intro hs
  apply Nat.Primes.not_summable_one_div
  exact hs.congr_cofinite (h.mono fun _ hp => Set.indicator_of_mem hp _)

/-- Some log window of width d beats any prescribed multiple of the square root
of its upper endpoint in prime coordinates. Otherwise the reciprocal sums of
the windows are bounded by a geometric series with ratio exp (-d/2). -/
private lemma many {P : Set Nat.Primes} (hP : large P) {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ b : ℝ, ∃ S : Finset Nat.Primes,
      (∀ p ∈ S, p ∈ P ∧ logPrime p ∈ Ico (b - d) b) ∧
      k * ⌈exp (b / 2)⌉₊ < S.card := by
  classical
  by_contra! h
  let bound (n : ℕ) := (2 * k * exp (d / 2)) * exp (n * (-d / 2))
  have hs : Summable bound :=
    (Real.summable_exp_nat_mul_iff.mpr (show -d / 2 < 0 by linarith)).mul_left _
  let index (p : Nat.Primes) := ⌊logPrime p / d⌋₊
  have window (n : ℕ) (p : Nat.Primes) (hp : index p = n) :
      logPrime p ∈ Ico (n * d + d - d) (n * d + d) := by
    have hl := Nat.floor_le (div_pos (logPrime_pos p) hd).le
    have hu := Nat.lt_floor_add_one (logPrime p / d)
    unfold index at hp
    rw [hp, le_div_iff₀ hd] at hl
    rw [hp, div_lt_iff₀ hd, add_mul, one_mul] at hu
    exact ⟨by simpa using hl, hu⟩
  apply hP
  apply summable_of_sum_le (c := ∑' n, bound n)
  · intro p
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  intro s
  rw [Finset.sum_indicator_eq_sum_filter]
  let t := s.filter (· ∈ P)
  change ∑ p ∈ t, (1 : ℝ) / p.val ≤ _
  have maps : ∀ p ∈ t, index p ∈ t.image index := fun _ => Finset.mem_image_of_mem index
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  have hnonneg (n : ℕ) : 0 ≤ bound n := by
    unfold bound
    positivity
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum _ (fun n _ => hnonneg n))
  intro n _
  let S := t.filter (fun p => index p = n)
  let b := n * d + d
  have good (p) (hp : p ∈ S) : p ∈ P ∧ logPrime p ∈ Ico (b - d) b := by
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp ht).2, window n p he⟩
  have hcard : (S.card : ℝ) ≤ k * (2 * exp (b / 2)) := by
    have hc : (S.card : ℝ) ≤ (k : ℝ) * ⌈exp (b / 2)⌉₊ := by
      exact_mod_cast h b S good
    refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
    have hb : 1 ≤ exp (b / 2) := by
      apply Real.one_le_exp_iff.mpr
      unfold b
      positivity
    linarith [Nat.ceil_lt_add_one (exp_pos (b / 2)).le]
  calc
    _ ≤ ∑ _ ∈ S, exp (-(n * d)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hl : n * d ≤ logPrime p := by simpa [b] using (good p hp).2.1
      rw [one_div, ← exp_logPrime p, ← exp_neg]
      exact exp_le_exp.mpr (neg_le_neg hl)
    _ ≤ k * (2 * exp (b / 2)) * exp (-(n * d)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le
    _ = bound n := by
      unfold bound b
      rw [← mul_assoc (k : ℝ), mul_comm (k : ℝ) 2, mul_assoc (2 * (k : ℝ)),
        ← exp_add, mul_assoc (2 * (k : ℝ)), ← exp_add]
      ring_nf

variable {G : QGroup}

private lemma re_eq {p : Nat.Primes} {z : Z G} {a : ℤ} (ht : z.t = logPrime p)
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    (z.g : ℍ).re = (a/2 : ℝ) * exp (-z.t/2) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [← ha, ht, neg_div, exp_neg, logPrime,
    show Real.log p.val / 2 = Real.log p.val * (1/2) by ring,
    ← rpow_def_of_pos hp, ← sqrt_eq_rpow]
  field_simp

private lemma trace_bound {p : Nat.Primes} {z : Z G} {a : ℤ}
    (ha : 2 * Real.sqrt p.val * (z.g : ℍ).re = a) :
    |(a : ℝ)| ≤ 2 * Real.sqrt p.val := by
  rw [← ha, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt p.val)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using qRe_le (z.g : ℍ))

/-- Divergence gives a triple with one integral trace in one phase ball,
even when the subgroup is not closed. -/
public lemma triple_of_large {H : Subgroup (Z G)} (h : large (admissible H))
    {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, Z.t x < Z.t y ∧ Z.t y < Z.t z ∧
      dist y x < d ∧ dist z x < d ∧
      ∃ c : ℝ,
        (x.g : ℍ).re = c * exp (-x.t/2) ∧
        (y.g : ℍ).re = c * exp (-y.t/2) ∧
        (z.g : ℍ).re = c * exp (-z.t/2) := by
  classical
  obtain ⟨t, -, htfin, htcover⟩ := (isCompact_univ (X := G)).finite_cover_balls (half_pos hd)
  let := htfin.fintype
  obtain ⟨b, S, good, hcard⟩ := many h hd (10 * Fintype.card t)
  let n := ⌈exp (b / 2)⌉₊
  change 10 * Fintype.card t * n < S.card at hcard
  have hn : 0 < n := Nat.ceil_pos.mpr (exp_pos _)
  have near (p : S) : logPrime p ∈ Ico (b - d) b := (good p p.property).2
  have witnesses (p : S) : ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val.val * (z.g : ℍ).re = a := (good p p.property).1
  choose z hz ht hh using witnesses
  choose a ha using hh
  have hcov (i : S) : ∃ g : t, dist (z i).g g.val < d/2 := by
    obtain ⟨g,hg,hg'⟩ := mem_iUnion₂.mp (htcover (mem_univ (z i).g))
    exact ⟨⟨g,hg⟩,hg'⟩
  choose g hg using hcov
  let code (p : S) := (a p, g p)
  let tags := Finset.Icc (-(2*n:ℤ)) (2*n) ×ˢ (Finset.univ : Finset t)
  have mem (p : S) (_ : p ∈ Finset.univ) : code p ∈ tags := by
    have le : (p.val.val : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc
        _ = exp (logPrime p) := (exp_logPrime p).symm
        _ ≤ exp b := exp_le_exp.mpr (near p).2.le
        _ = exp (b / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) 2
    have bound := (trace_bound (ha p)).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_iff.mpr ⟨by positivity, le⟩) zero_le_two)
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_univ _⟩
    exact_mod_cast abs_le.mp bound
  have size : tags.card * 2 < (Finset.univ : Finset S).card := by
    rw [Finset.card_univ, Fintype.card_coe]
    refine lt_of_le_of_lt ?_ hcard
    rw [show tags.card = (4*n+1)*Fintype.card t by
      simp [tags, Int.card_Icc]; omega]
    nlinarith [Nat.mul_le_mul_right (Fintype.card t) (show 1 ≤ n by omega)]
  obtain ⟨u, -, hit⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to mem size
  -- Take the first three primes with the same trace and the same phase ball.
  let T := Finset.univ.filter (fun i => code i = u)
  let p := T.orderEmbOfFin rfl
  change 2 < T.card at hit
  let i : Fin T.card := ⟨0, by omega⟩
  let j : Fin T.card := ⟨1, by omega⟩
  let k : Fin T.card := ⟨2,hit⟩
  have eq (m) : code (p m) = u := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl m)).2
  have mono : StrictMono (fun m => (z (p m)).t) := by
    intro i j h
    simp only [ht,logPrime]
    exact log_lt_log (by exact_mod_cast (p i).val.property.pos) (Nat.cast_lt.mpr (p.strictMono h))
  have close (m) : dist (z (p m)) (z (p i)) < d := by
    rw [Z.dist_eq, ht, ht, max_lt_iff, Real.dist_eq, abs_lt]
    have e : g (p m) = g (p i) := congrArg Prod.snd ((eq m).trans (eq i).symm)
    have hi := hg (p i)
    rw [← e] at hi
    constructor
    · obtain ⟨a,b⟩ := near (p i)
      obtain ⟨c,e⟩ := near (p m)
      constructor <;> linarith only [a,b,c,e]
    · exact (dist_triangle_right _ _ (g (p m)).val).trans_lt (by linarith [hg (p m),hi])
  have re (m) : ((z (p m)).g : ℍ).re = (u.1:ℝ)/2 * exp (-(z (p m)).t/2) := by
    rw [← show a (p m) = u.1 from congrArg Prod.fst (eq m)]
    exact re_eq (ht _) (ha _)
  exact ⟨_, hz (p i), _, hz (p j), _, hz (p k), mono (show i < j from Nat.zero_lt_succ 0),
    mono (show j < k from Nat.lt_succ_self 1), close j, close k, _, re i, re j, re k⟩

/-- Three nearby phases with the same integral trace in one log window. -/
public lemma triple {H : Subgroup (Z G)}
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a)
    {d : ℝ} (hd : 0 < d) :
    ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, Z.t x < Z.t y ∧ Z.t y < Z.t z ∧
      dist y x < d ∧ dist z x < d ∧
      ∃ c : ℝ,
        (x.g : ℍ).re = c * exp (-x.t/2) ∧
        (y.g : ℍ).re = c * exp (-y.t/2) ∧
        (z.g : ℍ).re = c * exp (-z.t/2) :=
  triple_of_large (large_of_cofinite (P := admissible H) h) hd

end OAI.NumberTheory.BSD.RADCOM.ST.Density
