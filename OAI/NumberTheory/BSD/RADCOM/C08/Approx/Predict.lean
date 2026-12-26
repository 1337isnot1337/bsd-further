/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

variable {Ω I C : Type*} [Fintype Ω]

namespace Law

variable (P : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x, P.w x * f x

lemma mono {f g} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (P.nn x)

lemma nonneg {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ ↦ mul_nonneg (P.nn x) (h x)

lemma const (r : ℝ) : (P.avg fun _ ↦ r) = r := by rw [avg, ← sum_mul, P.total, one_mul]

lemma add (f g) : (P.avg fun x ↦ f x + g x) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

lemma sum (s : Finset I) (f : Ω → I → ℝ) :
    (P.avg fun x ↦ ∑ i ∈ s, f x i) = ∑ i ∈ s, P.avg fun x ↦ f x i := by
  simp only [avg,mul_sum]; rw [sum_comm]

lemma expect [Fintype I] (f : Ω → I → ℝ) :
    (P.avg fun x ↦ 𝔼 i, f x i) = 𝔼 i, P.avg fun x ↦ f x i := by
  simp only [avg, mul_expect]; rw [expect_sum_comm]

lemma mul_right (f) (r : ℝ) :
    (P.avg fun x ↦ f x * r) = P.avg f * r := by
  simp only [avg, sum_mul, mul_assoc]

lemma event_not (p : Ω → Prop) :
    (P.avg fun x ↦ mark (¬p x)) = 1 - P.avg fun x ↦ mark (p x) := by
  rw [eq_sub_iff_add_eq, ← P.add]
  simp only [mark.not, sub_add_cancel, P.const]

lemma event_sum (p : Ω → Prop) [DecidablePred p] :
    (P.avg fun x ↦ mark (p x)) = ∑ x ∈ univ.filter p, P.w x := by
  rw [avg, sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [mark,h]

/-- Two samples; bound by two one-sample exceptions. -/
lemma two {p : Ω → Ω → Prop} {safe : Ω → Prop} {r : ℝ}
    (hs : 1 - r ≤ P.avg fun x ↦ mark (safe x))
    (h : ∀ x y, safe x → safe y → ¬p x y) :
    (P.avg fun x ↦ P.avg fun y ↦ mark (p x y)) ≤ 2*r := by
  have a x y : mark (p x y) ≤ mark (¬safe x) + mark (¬safe y) := by
    refine mark.or fun hp ↦ ?_
    by_contra! hh
    exact h x y hh.1 hh.2 hp
  refine le_trans (P.mono fun x ↦ P.mono (a x)) ?_
  simp only [P.add, P.const, P.event_not]
  linarith

/-- Minimize the mass of errors `e k` separately in each signal cell.
Summing `e k ^ 2` costs at most the probability of a bad pair with matching
signals, since each sample in cell `k` has error mass at least `e k` there. -/
private lemma center [Nonempty Ω] [Fintype C] (s : Ω → C) (bad : Ω → Ω → Prop) :
    ∃ guess : C → Ω, (P.avg fun y ↦ mark (bad (guess (s y)) y)) ^ 2 ≤
      Fintype.card C * (P.avg fun x ↦ P.avg fun y ↦ mark (s x = s y ∧ bad x y)) := by
  let err k x := P.avg fun y ↦ mark (k = s y ∧ bad x y)
  choose guess _ best using fun k ↦ exists_min_image univ (err k) univ_nonempty
  let e k := err k (guess k)
  have cells (w : C → ℝ) : ∑ k, w k * e k =
      P.avg fun x ↦ mark (bad (guess (s x)) x) * w (s x) := by
    simp_rw [mul_comm _ (e _), e, err, ← P.mul_right]
    rw [← P.sum univ (fun x k ↦ mark (k = s x ∧ bad (guess k) x) * w k)]
    have step (k l : C) (z : ℝ) : mark (k = l) * z = if k = l then z else 0 := by
      simp [mark, ite_mul]
    simp [mark.and, step]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) e
  rw [cells] at cs
  simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, fun k ↦ pow_two (e k),
    cells] at cs
  refine ⟨guess, cs.trans (mul_le_mul_of_nonneg_left (P.mono fun x ↦ ?_) (by positivity))⟩
  have nn : 0 ≤ e (s x) := P.nonneg fun _ ↦ mark.nn
  exact (mul_le_of_le_one_left nn mark.le_one).trans (best (s x) x (mem_univ _))

variable [Fintype I] [Nonempty I]

private lemma propagate {τ e : ℝ} {d : ℕ} {G : Web I d} (g : G.Hits τ)
    (A B : Ω → Ω → I → Prop) (he : 0 ≤ e)
    (edge : ∀ i j, j ∈ G.nb i →
      (P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)) ≤ e) :
    𝔼 j, 𝔼 i, (P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)) ≤ τ + d*e := by
  have h := P.mono fun x ↦ P.mono fun y ↦ g.bound (A x y) (B x y)
  simp only [P.expect, P.sum, P.add, P.const] at h
  rw [expect_comm]
  refine h.trans (add_le_add le_rfl (expect_le univ_nonempty fun i _ ↦ ?_))
  exact (sum_le_card_nsmul _ _ e (edge i)).trans
    ((nsmul_eq_mul ..).le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast G.degree i) he))

end Law

/-- Smallness conditions for prediction. For `m` possible signals, squared
error costs at most `m` times the bound on the risk of a bad pair. -/
def Threshold (τ ξ ρ : ℝ) (d m : ℕ) : Prop :=
  let risk := τ + d * (2 * ξ) + ξ
  0 ≤ ρ ∧ risk < 1 ∧ m * risk ≤ ρ ^ 2

variable [Fintype I] [Nonempty I] [Fintype C]

/--
Scalar prediction. Suppose along edges, one can approximately predict at
the target knowing the source signal, in the sense of `edge`: for typical
samples, any typical sample with matching signal can be used to estimate, up to
a small tolerance (specified via the predicate `bad`).

Then for some good vertex, from each good signal there is a predictor for
that vertex, with the same tolerance; small error in mean.
-/
theorem Law.predict
    [Nonempty Ω]
    (P : Law Ω)
    {τ ξ ρ : ℝ} {d : ℕ} {G : Web I d}
    (g : G.Hits τ) (hξ : 0 ≤ ξ) (ht : Threshold τ ξ ρ d (Fintype.card C))
    (good : I → Prop) (hg : 𝔼 i, mark (¬good i) ≤ ξ)
    (s : I → Ω → C) (bad : I → Ω → Ω → Prop)
    (edge : ∀ i j,
      good i → good j → j ∈ G.nb i
        → ∃ safe : Ω → Prop,
          (1 - ξ ≤ P.avg fun x ↦ mark (safe x))
            ∧ ∀ x y, safe x → safe y → s i x = s i y → ¬ bad j x y)
    : ∃ j,
      good j
        ∧ ∃ guess : I → C → Ω,
          𝔼 i, (P.avg fun y ↦ mark (good i ∧ bad j (guess i (s i y)) y)) ≤ ρ := by
  let A x y i := good i ∧ s i x = s i y
  let B x y j := good j ∧ bad j x y
  let c i j := P.avg fun x ↦ P.avg fun y ↦ mark (A x y i ∧ B x y j)
  have hc : 𝔼 j, ((𝔼 i, c i j) + mark (¬good j)) ≤ τ + d * (2 * ξ) + ξ := by
    rw [expect_add_distrib]
    refine add_le_add ?_ hg
    refine P.propagate g A B (by positivity) fun i j hij ↦ ?_
    by_cases h : good i ∧ good j
    · obtain ⟨safe, hp, hs⟩ := edge i j h.1 h.2 hij
      exact P.two hp fun x y hx hy ⟨⟨_, he⟩, _, hb⟩ ↦ hs x y hx hy he hb
    · apply P.two (safe := fun _ ↦ True)
      · simp only [mark.one trivial, P.const]; linarith only [hξ]
      · exact fun _ _ _ _ ⟨⟨hi, _⟩, hj, _⟩ ↦ h ⟨hi, hj⟩
  obtain ⟨j, _, hj⟩ := exists_le_of_expect_le univ_nonempty hc
  have hjg : good j := by
    by_contra hn
    rw [mark.one hn] at hj
    have hnn : 0 ≤ 𝔼 i, c i j := expect_nonneg fun i _ ↦ P.nonneg fun x ↦ P.nonneg fun y ↦ mark.nn
    linarith only [hj, ht.2.1, hnn]
  rw [mark.zero (not_not.mpr hjg), add_zero] at hj
  choose guess hguess using fun i ↦ P.center (s i) (fun x y ↦ good i ∧ bad j x y)
  let error i := P.avg fun y ↦ mark (good i ∧ bad j (guess i (s i y)) y)
  have cs := expect_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) error
  simp only [one_mul, one_pow, Fintype.expect_const] at cs
  refine ⟨j, hjg, guess, le_of_sq_le_sq (cs.trans ?_) ht.1⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hj (by positivity)).trans ht.2.2)
  rw [mul_expect]
  refine expect_le_expect fun i _ ↦ ?_
  simpa only [error, c, A, B, hjg, true_and, and_assoc, and_left_comm] using hguess i

/-- Parameter-selection convenience: holds at all sufficiently small positives. -/
def Tiny (p : ℝ → Prop) : Prop := ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 < x → x ≤ a → p x

namespace Tiny
variable {p q : ℝ → Prop} {a : ℝ}

lemma pick (h : Tiny p) : ∃ x, 0 < x ∧ p x :=
  let ⟨a,ha,h⟩ := h; ⟨a,ha,h a ha le_rfl⟩

lemma mono (h : Tiny p) (g : ∀ x, 0 < x → p x → q x) : Tiny q :=
  let ⟨a,ha,h⟩ := h; ⟨a,ha,fun x hx hxa ↦ g x hx (h x hx hxa)⟩

lemma and (h : Tiny p) (g : Tiny q) : Tiny fun x ↦ p x ∧ q x :=
  let ⟨a,ha,h⟩ := h; let ⟨b,hb,g⟩ := g
  ⟨min a b, lt_min ha hb, fun x hx hxab ↦
    let ⟨hxa,hxb⟩ := le_min_iff.mp hxab; ⟨h x hx hxa, g x hx hxb⟩⟩

lemma le (ha : 0 < a) : Tiny fun x ↦ x ≤ a := ⟨a,ha,fun _ _ h ↦ h⟩

lemma mul (c : ℝ) (ha : 0 < a) : Tiny fun x ↦ c * x ≤ a := by
  have hc : 0 < max c 1 := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  exact (le (div_pos ha hc)).mono fun x hx h ↦
    (mul_le_mul_of_nonneg_right (le_max_left ..) hx.le).trans ((le_div_iff₀' hc).mp h)

end Tiny

lemma threshold_exists {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ d, Tiny fun ξ ↦ Threshold τ ξ ρ d m := by
  obtain ⟨τ, hτ, hsmall, hm⟩ :=
    ((Tiny.le (show (0 : ℝ) < 1 / 4 by norm_num)).and (Tiny.mul (2 * m) (sq_pos_of_pos hρ))).pick
  refine ⟨τ, hτ, fun d ↦ (Tiny.mul (d * 2 + 1) hτ).mono fun ξ _ h ↦ ?_⟩
  have risk : τ + d * (2 * ξ) + ξ ≤ 2 * τ := by linarith only [h]
  exact ⟨hρ.le, risk.trans_lt (by linarith only [hsmall]),
    (mul_le_mul_of_nonneg_left risk (Nat.cast_nonneg _)).trans (by linarith only [hm])⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
