/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Discrete
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Combination

/-!
# Separated signs have large Rademacher width: discrete maximum principle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
open scoped BigOperators
open Real PermCharge

open Finset
variable {S I : Type} [Fintype I] [DecidableEq I]

def rademacher (W : (S → ℝ) → ℝ) (b : I → S → ZMod 2) : ℝ :=
  𝔼 z : I → ZMod 2, W (∑ i, signVal (z i) • signVec (b i))

def combine (b : I → S → ZMod 2) (z : I → ZMod 2) : (I → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun x := ∑ i, (x i * signVal (z i)) • signVec (b i)
  map_add' := by simp [add_mul, add_smul, sum_add_distrib]
  map_smul' := by simp [mul_assoc, mul_smul, smul_sum]

def sym (b : I → S → ZMod 2) (G : (S → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  𝔼 z : I → ZMod 2, G (combine b z x)

variable {W G : (S → ℝ) → ℝ}

theorem Width.sym_le
    (h : Width W) (b : I → S → ZMod 2) {M : ℝ} (hM : 0 ≤ M) {x} (hx : ∀ i, |x i| ≤ M)
    : sym b W x ≤ M * rademacher W b := by
  let u := M * rademacher W b
  have c : Convex ℝ {x | sym b W x ≤ u} := by
    rintro y (hy : sym b W y ≤ u) y' (hy' : sym b W y' ≤ u) r s hr hs hrs
    calc
      sym b W (r • y + s • y') ≤ r * sym b W y + s * sym b W y' := by
        unfold sym
        rw [mul_expect, mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_add, map_smul, map_smul]
        apply (h.add ..).trans
        rw [h.smul, h.smul, abs_of_nonneg hr, abs_of_nonneg hs]
      _ ≤ r * u + s * u := by gcongr
      _ = u := by rw [← add_mul, hrs, one_mul]
  have mem : x ∈ convexHull ℝ (Set.univ.pi (fun _ : I => {-M, M})) := by
    refine mem_convexHull_pi fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by linarith)]
    exact abs_le.mp (hx i)
  refine convexHull_min ?_ c mem
  rintro y hy
  change sym b W y ≤ M * rademacher W b
  have this (i) : ∃ e, y i = M * signVal e := by
    rcases hy i (Set.mem_univ _) with a | a
    · exact ⟨1, by simp [a]⟩
    · exact ⟨0, by simpa using a⟩
  choose e he using this
  rw [sym, rademacher, mul_expect]
  apply le_of_eq
  refine Fintype.expect_equiv (Equiv.addLeft e) _ _ fun z => ?_
  have k : combine b z y = M • ∑ i, signVal ((e + z) i) • signVec (b i) := by
    simp [combine, he, signVal_add, smul_sum, smul_smul, mul_assoc]
  rw [k, h.smul, abs_of_nonneg hM]
  rfl

def delta (i : I) : I → ℝ := fun j => if i = j then 1 else 0

theorem dd_sym (b : I → S → ZMod 2) (x) (i)
    : dd (sym b G) x (delta i) = 𝔼 z, dd G (combine b z x) (signVec (b i)) := by
  rw [dd]
  unfold sym
  rw [mul_expect, ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun z _ => ?_
  have k : combine b z (delta i) = signVal (z i) • signVec (b i) := by
    simp [combine, delta, ite_mul, ite_smul]
  rw [map_add, map_sub, k, dd]
  rcases eq_zero_or_one (z i) with h | h
  · simp [h]
  · simp [h, sub_eq_add_neg, add_comm]

/-- Coordinates where there is room for an unbiased step. -/
def live (M : ℝ) (x : I → ℝ) := univ.filter fun i => |x i| ≤ M - 1

def ss (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

theorem dd_ss (x : I → ℝ) (i) : dd ss x (delta i) = 2 := by
  simp only [dd, ss, Pi.add_apply, Pi.sub_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  have k : 2 = ∑ j, 2 * (delta i j)^2 := by simp [delta]
  exact (sum_congr rfl (fun _ _ => by ring)).trans k.symm

/--
Maximum principle on a cube. A strictly positive trace of discrete
second differences while the squared radius is at most R forces the
function to oscillate by at least R times the trace rate / 4.
-/
theorem cube
    [Nonempty I]
    (V : (I → ℝ) → ℝ)
    {M R c B : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (upper : ∀ x, (∀ i, |x i| ≤ M) → V x ≤ V 0 + B)
    (tr : ∀ x,
      (∀ i, |x i| ≤ M) → ss x ≤ R → Fintype.card I * (4 * c) ≤ ∑ i ∈ live M x, dd V x (delta i))
    : c * R ≤ B := by
  by_contra! lt
  let f x := V x - c * ss x
  let A := f '' {x | ∀ i, |x i| ≤ M}
  have hz : V 0 ∈ A := ⟨0, by simpa using (fun (_ : I) => hM), by simp [f, ss]⟩
  have bd : BddAbove A := by
    refine ⟨V 0 + B, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (sub_le_self _ <| mul_nonneg hc.le (sum_nonneg fun _ _ => sq_nonneg _)).trans (upper y hy)
  obtain ⟨_, ⟨x,hx,rfl⟩, mx⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_, hz⟩)
    (show sSup A - min (c / 2) (c * R - B) < sSup A from
      sub_lt_self _ (lt_min (by positivity) (sub_pos.mpr lt)))
  have near (y : I → ℝ) (hy : ∀ i, |y i| ≤ M) : f y ≤ f x + c / 2 := by
    linarith [show f y ≤ sSup A from le_csSup bd ⟨y,hy,rfl⟩, min_le_left (c/2) (c*R-B)]
  have hr : ss x ≤ R := by
    apply le_of_mul_le_mul_left _ hc
    unfold f at mx
    linarith [le_csSup bd hz, min_le_right (c/2) (c*R-B), upper x hx]
  have h (i) (hi : i ∈ live M x) : dd V x (delta i) ≤ 3*c := by
    have m := abs_le.mp (mem_filter.mp hi).2
    have p := near (x + delta i) (fun j => by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j)
    have q := near (x - delta i) (fun j => by
      by_cases e : i = j
      · subst j; simp [delta, abs_le]; constructor <;> linarith
      · simpa [delta,e] using hx j)
    have t := dd_ss x i
    unfold dd at t ⊢
    unfold f at p q
    linarith only [p,q, congrArg (c * ·) t]
  have q := (tr x hx hr).trans (sum_le_sum h)
  rw [sum_const, nsmul_eq_mul] at q
  have z : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith [mul_le_mul_of_nonneg_right (show ((live M x).card : ℝ) ≤ Fintype.card I by
    exact_mod_cast card_le_univ _) hc.le, mul_pos z hc]

variable {b : I → S → ZMod 2}

/-- Each lost separator costs at least M² / 2 in squared radius. -/
theorem Separates.live_half
    {M m : ℝ} (h : Separates b univ m) (hM : 4 ≤ M) {x} (hx : ss x ≤ M ^ 2 * m / 4)
    : Separates b (live M x) (m / 2) := by
  intro i j ne
  let D := univ.filter fun k => b k i ≠ b k j
  have loss : ((D \ live M x).card : ℝ) * (M ^ 2 / 2) ≤ ss x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun k hk => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    have lt : M - 1 < |x k| := by simpa [live] using (mem_sdiff.mp hk).2
    rw [← sq_abs (x k)]
    exact le_trans (show M ^ 2 / 2 ≤ (M - 1) ^ 2 by nlinarith)
      (pow_le_pow_left₀ (by linarith) lt.le 2)
  have cnt := h i j ne
  change m ≤ (D.card : ℝ) at cnt
  rw [← card_sdiff_add_card_inter D (live M x), Nat.cast_add] at cnt
  simp only [D, filter_inter, univ_inter] at cnt loss
  apply le_of_mul_le_mul_right _ (show 0 < M ^ 2 by positivity)
  linarith only [loss, hx, mul_le_mul_of_nonneg_right cnt (sq_nonneg M)]

variable [Fintype S] [Nonempty I] {d : ℝ}
local notation "N" => (Fintype.card I : ℝ)

private theorem estimate
    [DecidableEq S]
    (h : Width W) (hd : 0 < d) (sep : Separates b univ (d * N))
    (a : S → ZMod 2)
    (T : ℕ) (M : ℝ)
    (g : Regular W (shifts S) G)
    (hw : 0 < W (signVec a))
    (ht : 0 < T) (hM : 4 ≤ M)
    (err : ∀ x, |G x - W x| ≤ T * W (signVec a) / 8)
    (small : M * rademacher W b ≤ T * W (signVec a) / 8)
    : (d * T * W (signVec a) / 32) * (M ^ 2 * (d * N) / 4) ≤ T ^ 2 * (M * rademacher W b) := by
  apply cube (sym b (pot G (signVec a) T)) (by linarith : 0 ≤ M) (by positivity)
  · intro x hx
    calc
      _ ≤ sym b (pot G (signVec a) T) 0 + T ^ 2 * sym b W x := by
        unfold sym
        rw [mul_expect, ← expect_add_distrib]
        apply expect_le_expect
        intro z _
        rw [map_zero]
        exact pot_le g.lip ..
      _ ≤ _ := by gcongr; exact h.sym_le b (by linarith) hx
  · intro x hx hr
    have k := sep.live_half hM hr
    have p : 0 ≤ d * N / 2 := by positivity
    have tr :=
      expect_le_expect (s := (univ : Finset (I → ZMod 2))) fun z _ =>
        g.trace_pot h err a T (combine b z x) p k
    rw [← mul_expect, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect,
        expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm]
      at tr
    simp_rw [dd_sym]
    have e : sym b W x ≤ T * W (signVec a) / 8 := (h.sym_le b (by linarith) hx).trans small
    unfold sym at e
    linarith only [tr, mul_le_mul_of_nonneg_left e p]

/-- The cube may grow inversely with separation. This balances its
squared radius against the cost of symmetrization, giving linear dependence on d. -/
theorem Width.compare_linear
    (h : Width W) (hd : 0 < d) (sep : Separates b univ (d * N)) (a : S → ZMod 2)
    : d / 32 * W (signVec a) * √N ≤ rademacher W b := by
  classical
  let w := W (signVec a)
  rcases (h.nonneg (signVec a)).eq_or_lt with e | hw
  · rw [← e, mul_zero, zero_mul]
    exact expect_nonneg fun _ _ => h.nonneg _
  change 0 < w at hw
  obtain ⟨G, B, g, err⟩ := h.exists_regular finite_shifts
  have np : 0 < N := by exact_mod_cast Fintype.card_pos
  obtain ⟨T, t⟩ := exists_nat_gt (max (8 * B / w) (d * √N))
  obtain ⟨e, s⟩ := max_le_iff.mp t.le
  have tp : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) s
  let M := 4 * T / (d * √N)
  have mh : 4 ≤ M := (le_div_iff₀ (by positivity)).mpr (by gcongr)
  have mt : M * (d * √N) = 4 * T := div_mul_cancel₀ _ (by positivity)
  rw [div_le_iff₀ hw] at e
  by_contra! k
  have small : M * rademacher W b < T * w / 8 := by
    have bound := mul_lt_mul_of_pos_left k (show 0 < M by linarith)
    change M * rademacher W b < M * (d / 32 * w * √N) at bound
    linarith only [bound, congrArg (fun u => u * w) mt]
  have q := estimate h hd sep a T M g hw (by exact_mod_cast tp) mh
    (fun x => (err x).trans (by linarith)) small.le
  unfold w at small
  have sq : (M * (d * √N)) ^ 2 = (4 * T : ℝ) ^ 2 := congrArg (· ^ 2) mt
  simp only [mul_pow, sq_sqrt np.le] at sq
  linarith only [q, mul_lt_mul_of_pos_left small (sq_pos_of_pos tp),
    congrArg (fun u => u * (T * W (signVec a))) sq]

theorem Width.compare
    (h : Width W) (hd : 0 < d) (hd' : d ≤ 1) (sep : Separates b univ (d * N)) (a : S → ZMod 2)
    : d ^ 2 / 256 * W (signVec a) * √N ≤ rademacher W b := by
  refine le_trans ?_ (h.compare_linear hd sep a)
  have coef : d ^ 2 / 256 ≤ d / 32 := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coef (h.nonneg _)) (by positivity)

end OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
