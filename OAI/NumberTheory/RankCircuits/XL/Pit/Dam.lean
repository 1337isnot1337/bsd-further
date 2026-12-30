/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Water
public import OAI.NumberTheory.RankCircuits.XL.Pit.Trellis

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Water

variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] [TopologicalSpace R] (I : Water p R)

structure Across (a : G p → R) : Prop where
  cont : Continuous a
  start (g) : a g ∈ I 6
  law (g h) : diff 1 a g h ∈ I 9

variable {I} {a b : G p → R} [IsTopologicalRing R]

lemma Across.sub (ha : I.Across a) (hb : I.Across b) : I.Across (a-b) where
  cont := ha.cont.sub hb.cont
  start _ := sub_mem (ha.start _) (hb.start _)
  law g h := by rw [diff_sub]; exact sub_mem (ha.law ..) (hb.law ..)

lemma Across.neg (ha : I.Across a) : I.Across (-a) where
  cont := ha.cont.neg
  start _ := neg_mem (ha.start _)
  law g h := by
    convert neg_mem (ha.law g h) using 1
    simp only [diff_one,Pi.neg_apply]
    abel

variable {n : ℕ} {v : G p → R}

private lemma Across.row (ha : I.Across a) {x : R} (hx : x ∈ I n)
    (s : Sight (I (n+6)) (I (n+9))) :
    Tip 1 (fun h => s.see (x * a h)) := by
  refine s.tip 1 1 (fun _ => map_one _)
    (fun h => x * a h) (continuous_const.mul ha.cont)
    (fun _ => I.mul hx (ha.start _)) (fun g h => ?_) (fun e => (e rfl).elim)
  rw [diff_one, ← mul_sub, ← mul_sub, ← diff_one]
  exact I.mul hx (ha.law ..)

private lemma expand_product (L : Lock p)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (law : ∀ g h, diff (χ p) v g h ∈ I (n+6))
    (s : Sight (I (n+6)) (I (n+9))) {x : R} (hx : x ∈ I 6) (g) :
    s.see (v g * x) = ∑ i, s.see (v (L.high i) * x) * L.B i g := by
  apply Eq.symm
  apply L.expand_high (y := fun j => s.see (v j * x))
  refine s.tip (ω p) (χ p) red_χ (fun j => v j * x) (cv.mul continuous_const)
    (fun _ => I.mul (hv _) hx) (fun j k => ?_) ?_
  · rw [diff, ← smul_mul_assoc, ← sub_mul, ← sub_mul, ← diff]
    exact I.prod (law ..) hx
  · intro _
    rw [pin, zero_mul]
    exact zero_mem _

variable [T2Space R] [ContinuousSMul ℤ_[p] R]

lemma dam (L : Lock p) (ha : I.Across a) (hb : I.Across b)
    (cv : Continuous v) (hv : ∀ g, v g ∈ I n) (pin : v (tau p) = 0)
    (approx : ∀ g h, diff (χ p) v g h - (v g * a h + χ p g • (v h * b g)) ∈ I (n+9)) :
    ∑ i, v (L.high i) * (a (L.flat i) - b (L.flat i)) ∈ I (n+9) := by
  have va (g h) := I.mul (hv g) (ha.start h)
  have vb (g h) := I.mul (hv g) (hb.start h)
  have terms (g h) := add_mem (va g h) (I.sm (χ p g) (vb h g))
  have law (g h) : diff (χ p) v g h ∈ I (n+6) := by
    have := add_mem (I.down (approx g h) (show n+6 ≤ _ by omega)) (terms g h)
    rwa [sub_add_cancel] at this
  simp only [mul_sub]
  have d (i) := sub_mem (va (L.high i) (L.flat i)) (vb (L.high i) (L.flat i))
  refine I.detect ((I _).sum_mem (fun i _ => d i)) (by omega) (fun s => ?_)
  have z := L.kills_diff (I n) (I.fg _) (I.span le_rfl) s cv hv
    (by rw [pin]; exact zero_mem _) law
  -- Expand only the vertical factor. The readout evaluates each remaining row.
  let row (u : G p → R) (i : Idx) := fun h => s.see (v (L.high i) * u h)
  have e : (fun g h => s.see (diff (χ p) v g h)) =
      ∑ i, (cup (L.B i) (row a i) + cap (row b i) (L.B i)) := by
    funext g h
    rw [s.eq (law ..) (terms ..) (approx ..), s.add (va ..) (I.sm _ (vb ..)),
      s.scale _ (vb ..), red_χ, expand_product L cv hv pin law s (ha.start h),
      expand_product L cv hv pin law s (hb.start g), Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [Finset.sum_apply, Pi.add_apply, cup_val, cap, row]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e, map_sum] at z
  rw [Lock.see_two s d]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
  unfold row
  rw [map_add, L.read_cup i (ha.row (hv (L.high i)) s),
    L.read_cap i (hb.row (hv (L.high i)) s), s.sub (va ..) (vb ..), sub_eq_add_neg]

end Water
end OAI.NumberTheory.RankCircuits.XL.Pit
