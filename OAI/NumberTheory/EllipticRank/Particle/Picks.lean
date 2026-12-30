/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Round
public import OAI.NumberTheory.EllipticRank.Particle.Ledger
import OAI.NumberTheory.EllipticRank.Inv.Game.Sep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

open OAI.NumberTheory.RankCircuits.NSA

variable {I C : Type} [Fintype I] {R : ℕ} {e M : ℝ}

def compares (e : ℝ) (f g : X) : Cell X where
  zone := {x | x f ≤ (1+e)*x g}
  closed := isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  convex := by
    intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]

variable (key : I → C → X)

private def clip (M : ℝ) (x : Point X) (i : I) (c : C) := max 1 (min M (x (key i c)))

private theorem contest [Nonempty I]
    (ok : Budget e M (Fintype.card I) R) (v : D.Viable L R)
    (box : ∀ i c, D.Ded L (2 * R) (fun x => x (key i c) ∈ Set.Icc 1 M))
    (a : I → C)
    (fail_a
      : ¬ D.Viable (L ∪ Set.range (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R)
    : ∃ q : I → FMeasure C,
      (∀ i, (q i).supp.card ≤ R) ∧ (∑ i, (q i).mass = 1)
        ∧ D.Ded L (R ^ 3) (fun x =>
          (1 + e) * (∑ i, (q i).eval (clip key M x i))
            ≤ ∑ i, (q i).mass * clip key M x i (a i)) := by
  obtain ⟨s, w, t, sub, size, fs⟩ := fail fail_a
  let diff : Point X →ₗ[ℝ] (s → ℝ) :=
    LinearMap.pi (fun k =>
      LinearMap.proj (key k.val.1 (a k.val.1)) - (1 + e) • LinearMap.proj (key k.val.1 k.val.2))
  -- The contest only needs a nonnegative average. Apply minimax to the differences
  -- on this locus, with no choice of a uniform positive margin.
  have no (x) (hx : x ∈ D.locus t) : ¬ ∀ k, diff x k < 0 :=
    fun h => fs x hx fun i hi => sub_nonpos.mp (h ⟨i, hi⟩).le
  have : Nonempty s :=
    let ⟨x, hx⟩ := v.here sub size
    (not_forall.mp (no x hx)).nonempty
  obtain ⟨u, nonneg, total, avg⟩ :=
    Inv.Palette.frequencies _ ((D.convex_locus t).linear_image diff)
      (by rintro _ ⟨x, hx, rfl⟩; exact no x hx)
  -- Give each comparison its minimax weight at its own task and rival color.
  let q (i : I) := ((FMeasure.count (univ.filter fun k : s => k.val.1 = i)).density
    u (fun k _ => nonneg k)).map (fun k => k.val.2)
  have ev (f : I → C → ℝ) :
      ∑ i, (q i).eval (f i) = ∑ k : s, u k * f k.val.1 k.val.2 := by
    simp only [q, FMeasure.eval_map, FMeasure.eval_density, FMeasure.eval_count, sum_filter]
    rw [sum_comm]
    simp
  have h : D.Ded L R (fun x => 0 ≤ ∑ k, u k * diff x k) :=
    ⟨t, sub, size, fun x hx => avg _ ⟨x, hx, rfl⟩⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    refine (card_le_card (supp_map_univ _ _)).trans (card_image_le.trans ?_)
    simpa using w
  · simpa only [FMeasure.eval_one, mul_one, total] using ev (fun _ _ => 1)
  have eq i c : D.Ded L (2 * R) (fun x => clip key M x i c = x (key i c)) :=
    (box i c).implies (fun _ hx => by rw [clip, min_eq_right hx.2, max_eq_right hx.1])
  have g := gather (fun k : I × C => (eq k.1 (a k.1)).pair (eq k.1 k.2)) s
  refine (((h.pair g).weaken ?_).implies ?_)
  · calc
      _ ≤ R + R * (2 * R + 2 * R) := by gcongr
      _ ≤ R ^ 3 := by
        have h : 16 ≤ R := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans ok.tasks
        nlinarith [Nat.mul_le_mul_right (R ^ 2) h]

  · intro x hx
    simp_rw [← FMeasure.eval_const]
    rw [ev, ev (fun i _ => clip key M x i (a i)), ← sub_nonneg, mul_sum, ← sum_sub_distrib]
    refine hx.1.trans_eq (sum_congr rfl fun k _ => ?_)
    rw [(hx.2 _ k.property).1, (hx.2 _ k.property).2, mul_left_comm (1 + e), ← mul_sub]
    rfl

/--
The particle lemma for a sparse LP. There are simultaneous
picks, one per task; we can extend by all comparisons against each
rival. Uses box bounds (also allowed as sparse deductions).
-/
theorem picks
    [Nonempty C]
    (T : ℕ) (enough : 2 * M < (1 + e) ^ T)
    (ok : Budget e M (Fintype.card I) R) (v : D.Viable L (R ^ (5 + 9 * T)))
    (box : ∀ i c, D.Ded L (2 * R) (fun x => x (key i c) ∈ Set.Icc 1 M))
    : ∃ a : I → C,
      D.Viable (L ∪ Set.range (fun k : I × C => compares e (key k.1 (a k.1)) (key k.1 k.2))) R := by
  have vr : D.Viable L R := v.weaken (le_self_pow₀ (by have := ok.two; omega) (by omega))
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨isEmptyElim, by rw [Set.range_eq_empty, Set.union_empty]; exact vr⟩
  | inr h =>
    by_contra! no
    choose q s one ded using fun a => contest key ok vr box a (no a)
    let g : Game := { I, C, R, e, M, ok, challenge := q, sparse := s, one }
    obtain ⟨d, small, bad⟩ := g.obstruct_small T enough
    have w : d.card * R ^ 3 ≤ R ^ (5 + 9 * T) := by
      refine (Nat.mul_le_mul_right _ (show d.card ≤ R ^ (2 + 9 * T) from small)).trans ?_
      rw [← pow_add, show 2 + 9 * T + 3 = 5 + 9 * T by omega]
    obtain ⟨x, hx⟩ := v.witness (gather ded d) w
    exact bad (clip key M x) (fun _ _ => ⟨le_max_left .., max_le ok.one (min_le_left ..)⟩) hx
