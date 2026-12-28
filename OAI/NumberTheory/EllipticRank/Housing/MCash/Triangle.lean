/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Cash.L.Triangle
open Proof

attribute [local instance] Setup.f Setup.o
universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h
variable [Law K]
open Law (log)

/--
Cases, for x+y=z:
* z,x positive, log(x) > log(z) - 1
* z,x negative, log(x) > log(z) - 1
* z,y positive, log(y) > log(z) - 1
* z,y negative, log(y) > log(z) - 1
* z zero.
-/
def rZ : Row := ⟨5, 10, 16⟩
def rX : Row := ⟨29, 30, 28⟩
def rY : Row := ⟨23, 27, 19⟩
def rG : Row := ⟨31, 28, 28⟩
def rH : Row := ⟨31, 19, 19⟩

theorem gap_pos {z x : K} (hz : 0 < z) (h : z ≤ 2 * x) : 0 < x ∧ 0 < log x - (log z - 1) := by
  have hx : 0 < x := by linarith
  have : log z ≤ log (2 * x) := by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Law.strict _ _ hz h).le
  rw [Law.prod _ _ (by norm_num) hx.ne'] at this
  exact ⟨hx, by linarith [(Law.two (K := K)).2]⟩

theorem gap_neg {z x : K} (hz : z < 0) (h : 2 * x ≤ z) : x < 0 ∧ 0 < log x - (log z - 1) := by
  simpa [Law.neg] using gap_pos (x := -x) (neg_pos.mpr hz) (by linarith)

/-- Selector: z*(x-y) nonnegative for x-winner, negative for y-winner. -/
def rS : Row := ⟨19, 28, 19⟩

theorem sat (z x y : K) (h : x + y = z)
    : rZ.obs z &&& rX.obs x &&& rY.obs y &&& rG.obs (log x - (log z - 1))
        &&& rH.obs (log y - (log z - 1)) &&& rS.obs (z * (x - y))
      ≠ 0 := by
  simp only [Row.obs, rZ, rX, rY, rG, rH, rS]
  by_cases hz : z = 0
  · simp only [hz, zero_mul, lt_self_iff_false, ↓reduceIte]
    split_ifs
    all_goals decide
  -- The selector picks the larger summand for positive z and the smaller
  -- summand for negative z. Its magnitude is at least half the magnitude of z.
  have winner (a b : K) (sum : a + b = z) (sel : 0 ≤ z * (a - b)) :
      (0 < z ∧ 0 < a ∧ 0 < log a - (log z - 1)) ∨
      (z < 0 ∧ a < 0 ∧ 0 < log a - (log z - 1)) := by
    rcases lt_or_gt_of_ne hz with hn | hp
    · have hab := nonpos_of_mul_nonneg_right sel hn
      exact Or.inr ⟨hn, gap_neg hn (by linarith only [sum, hab])⟩
    · have hab := nonneg_of_mul_nonneg_right sel hp
      exact Or.inl ⟨hp, gap_pos hp (by linarith only [sum, hab])⟩
  by_cases hs : z * (x - y) < 0
  · have hy := winner y x ((add_comm y x).trans h) (by
      rw [← neg_sub x y, mul_neg]
      exact neg_nonneg.mpr hs.le)
    grind only
  · have hx := winner x y h (le_of_not_gt hs)
    grind only

theorem conflict
    (z x y l m n d g h e sel : K)
    (sum : AddOK x y z) (hz : Link z l) (hx : Link x m) (hy : Link y n) (hd : Diff l oneK d)
    (hg : Diff m d g) (hh : Diff n d h) (he : Diff x y e) (ms : MulOK z e sel)
    (i j k a b c : Nat) (v : D z i) (w : D x j) (s : D y k) (p : D g a) (q : D h b) (t : D sel c)
    (no : (rZ.casesFor i &&& rX.casesFor j &&& rY.casesFor k &&& rG.casesFor a &&& rH.casesFor b
        &&& rS.casesFor c)
      == 0)
    : False := by
  unfold Link at *
  rw [diffEq hg, diffEq hd, ← hz, ← hx, oneK, ← normOne] at p
  rw [diffEq hh, diffEq hd, ← hz, ← hy, oneK, ← normOne] at q
  rw [← (show z * e = sel from ms), diffEq he] at t
  exact Row.done (sat z x y sum)
    (Row.step
      (Row.step
        (Row.step (Row.step (Row.step (rZ.obsBelow _ _ v) (rX.obsBelow _ _ w)) (rY.obsBelow _ _ s))
          (rG.obsBelow _ _ p))
        (rH.obsBelow _ _ q))
      (rS.obsBelow _ _ t))
    no

end OAI.NumberTheory.RankCircuits.Cash.L.Triangle
