/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.Cat.Cut
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Flags

/-!
# Pairing a ladder with cuts

The reward of a cut `U` is the total of scores on `U`, expressed using
intersection lengths with the ladder. We control increments of reward,
in particular for a nested pair `C ≤ D` and its intersections with a cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {S : Sheet} [S.Length]

/-- Total paired score. -/
def reward (F : ℝ → S.Cut) (U : S.Cut) : ℝ :=
  pay (fun t => len (F t ⊓ U))

variable {F G : ℝ → S.Cut} {X C D : S.Cut} {a : ℝ}

@[simp] theorem reward_bot (F : ℝ → S.Cut) : reward F ⊥ = 0 := by simp [reward]

theorem reward_sub (F : ℝ → S.Cut) (C D) :
    reward F D - reward F C = pay (fun t => len (F t ⊓ D) - len (F t ⊓ C)) :=
  (pay_sub ..).symm

theorem inf_delta (N : S.Cut) (cd : C ≤ D) :
    len (N ⊓ D) - len (N ⊓ C) = gap (N ⊓ D) C := by
  rw [gap_eq, inf_assoc, inf_eq_right.mpr cd]

/-- Intersecting both endpoints with `V` restricts the level to `N ⊓ V`. -/
private theorem inf_delta_inf (N V : S.Cut) (cd : C ≤ D) :
    len (N ⊓ (D ⊓ V)) - len (N ⊓ (C ⊓ V)) = gap (N ⊓ (D ⊓ V)) C := by
  rw [inf_comm D V, inf_comm C V, ← inf_assoc, ← inf_assoc, inf_delta _ cd]

namespace Ladder
variable (f : Ladder X F)
include f

theorem reward_mono (g : Ladder X G) (l : F ≤ G) (cd : C ≤ D) :
    reward F D - reward F C ≤ reward G D - reward G C := by
  rw [reward_sub, reward_sub]
  refine f.pay_mono g (fun N => len (N ⊓ D) - len (N ⊓ C)) fun t => ?_
  rw [inf_delta _ cd, inf_delta _ cd]
  exact gap_mono_left (inf_le_inf_right _ (l t)) _

theorem reward_bump (cx : C ≤ X) (a) :
    reward (bump F a) C = reward F C + a * len C := by
  simpa [reward, inf_eq_right.mpr cx] using f.pay_bump (fun N => len (N ⊓ C)) a

theorem reward_motion (g : Ladder X G) (l : F ≤ bump G a) (cd : C ≤ D) (dx : D ≤ X) :
    reward F D - reward F C ≤ reward G D - reward G C + a * (len D - len C) := by
  refine (f.reward_mono (g.bump_ok _) l cd).trans_eq ?_
  rw [g.reward_bump dx, g.reward_bump (cd.trans dx)]
  ring

theorem reward_ceil (hi : Ceil F a) (cd : C ≤ D) (dx : D ≤ X) :
    reward F D - reward F C ≤ a * (len D - len C) := by
  refine (f.reward_mono (ladder_rung ..) (f.le_rung hi) cd).trans_eq ?_
  rw [reward_sub, pay_rung (fun N => len (N ⊓ D) - len (N ⊓ C))]
  simp [inf_eq_right.mpr dx, inf_eq_right.mpr (cd.trans dx)]

theorem reward_le (hi : Ceil F a) (dx : D ≤ X) : reward F D ≤ a * len D := by
  simpa using f.reward_ceil hi bot_le dx

omit f in
theorem len_transfer (C D V : S.Cut) (cd : C ≤ D) :
    len ((D ⊓ V) ⊔ C) - len C = len (D ⊓ V) - len (C ⊓ V) := by
  rw [inf_comm D V, inf_comm C V, inf_delta _ cd, gap_eq_sup]

theorem reward_transfer (cd : C ≤ D) (V : S.Cut) (dx : D ≤ X) :
    reward F (D ⊓ V) - reward F (C ⊓ V) ≤ reward F ((D ⊓ V) ⊔ C) - reward F C := by
  rw [reward_sub, reward_sub]
  -- Adjoining C enlarges the intersection at each level but preserves the full gap.
  simp only [inf_delta_inf _ _ cd, inf_delta _ (show C ≤ (D ⊓ V) ⊔ C from le_sup_right)]
  apply (f.step.map (fun N => gap (N ⊓ (D ⊓ V)) C)).pay_le
    (f.step.map (fun N => gap (N ⊓ ((D ⊓ V) ⊔ C)) C))
  · have hx : D ⊓ V ≤ X := inf_le_left.trans dx
    filter_upwards [f.full] with t ht
    rw [ht, inf_eq_right.mpr hx, inf_eq_right.mpr (sup_le hx (cd.trans dx)), gap_sup]
  · exact f.nil.mono fun t e => by simp [e]
  · exact fun _ => gap_mono_left (inf_le_inf_left _ le_sup_left) C

end Ladder

structure Portion (F : ℝ → S.Cut) (C D P : S.Cut) (r : ℝ) : Prop where
  lo : C ≤ P
  hi : P ≤ D
  width : len P - len C = r * (len D - len C)
  exact_gain : reward F P - reward F C = r * (reward F D - reward F C)

/-- On a subinterval `[C, P]` of `[C, D]`, projecting `N` into `[C, D]`
preserves the increment in intersection length. -/
private theorem projected_delta (N : S.Cut) {P : S.Cut} (cp : C ≤ P) (pd : P ≤ D) :
    len (N ⊓ P) - len (N ⊓ C) = len ((C ⊔ N ⊓ D) ⊓ P) - len C := by
  rw [inf_delta _ cp, gap_eq_sup, sup_comm _ C, sup_inf_assoc_of_le _ cp,
    inf_assoc, inf_eq_right.mpr pd]

theorem portion (F : ℝ → S.Cut) (cd : C ≤ D) (I : S.Cut) (r : ℝ)
    (c : len (C ⊓ I) = r * len C)
    (d : len (D ⊓ I) = r * len D)
    (n : ∀ t, len ((C ⊔ F t ⊓ D) ⊓ I) = r * len (C ⊔ F t ⊓ D)) :
    Portion F C D (C ⊔ D ⊓ I) r where
  lo := le_sup_left
  hi := sup_le cd inf_le_left
  width := by rw [sup_comm, Ladder.len_transfer _ _ _ cd, c, d, mul_sub]
  exact_gain := by
    rw [reward_sub, reward_sub, ← pay_const_mul]
    refine pay_congr fun t => ?_
    -- Project the level into [C, D] for both increments.
    have hi : C ⊔ I ⊓ D ≤ D := sup_le cd inf_le_right
    have ht : C ⊔ F t ⊓ D ≤ D := sup_le cd inf_le_right
    rw [inf_comm D I, projected_delta (F t) le_sup_left hi,
      projected_delta (F t) cd le_rfl, inf_eq_left.mpr ht]
    -- By symmetry of the meet we can now undo the projection of I.
    rw [inf_comm (C ⊔ F t ⊓ D), ← projected_delta I le_sup_left ht,
      inf_comm I, inf_comm I C, n, c, mul_sub]

/-- Upper estimate using two nested horizontal portions. On the smaller portion
both rewards are exactly proportional to the reward over the whole step. On the
larger portion the second one still is; we can transfer this bound. -/
theorem Ladder.portion_le (f : Ladder X F) (g : Ladder X G)
    (l : F ≤ bump G a) (l' : G ≤ bump F a)
    (dx : D ≤ X)
    {r k : ℝ} (rk : r ≤ k)
    {P Q} (qp : Q ≤ P)
    (fq : Portion F C D Q r)
    (gq : Portion G C D Q r)
    (gp : Portion G C D P k) :
    reward F P - reward F C ≤
      k * (reward F D - reward F C) + 2*a*(k-r)*(len D-len C) := by
  have hh := mul_le_mul_of_nonneg_left
    (g.reward_motion f l' (gp.lo.trans gp.hi) dx) (sub_nonneg.mpr rk)
  have h := f.reward_motion g l qp (gp.hi.trans dx)
  rw [← sub_sub_sub_cancel_right (len P) (len Q) (len C), gp.width, gq.width] at h
  linarith only [hh, h, fq.exact_gain, gq.exact_gain, gp.exact_gain]

theorem Ladder.upper (f : Ladder X F) {M : ℝ} (hi : Ceil F M)
    (dx : D ≤ X)
    (V) {k err : ℝ} {P}
    (cd : C ≤ D)
    (wp : len P - len C = k * (len D - len C))
    (pv : P ≤ (D ⊓ V) ⊔ C)
    (h : reward F P - reward F C ≤ k * (reward F D - reward F C) + err) :
    reward F (D ⊓ V) - reward F (C ⊓ V) ≤
      k * (reward F D - reward F C) + err +
      M * (len (D ⊓ V) - len (C ⊓ V) - k * (len D - len C)) := by
  rw [← wp, ← Ladder.len_transfer _ _ _ cd, sub_sub_sub_cancel_right]
  linarith only [h, f.reward_transfer cd V dx,
    f.reward_ceil hi pv ((sup_le inf_le_left cd).trans dx)]

/-- Two-tier lower estimate, using a basic guarantee through score
`s-a`, and above it rewards of another ladder paired with `I`. -/
theorem Ladder.lower (f : Ladder X F) (nn : F 0 = X) {Y}
    (g : Ladder Y G) (low : G (-a) = Y)
    {s w : ℝ} (hs : a ≤ s)
    {B I} (ib : I ≤ B) (iy : I ≤ Y)
    (shallow : ∀ t, t ≤ s-a → w * len B ≤ len (F t ⊓ D) - len (F t ⊓ C))
    (deep : ∀ t, s-a < t →
      w * len (G (t-s) ⊓ I) ≤ len (F t ⊓ D) - len (F t ⊓ C)) :
    w * (s * len B + reward G I - a * (len B - len I)) ≤
      reward F D - reward F C := by
  -- The rung pays for the part of B outside I, and the shifted ladder for I.
  let k (U : S.Cut) := len U - len (U ⊓ I)
  suffices pay (fun t => w * (len (bump G s t ⊓ I) + k (rung B (s-a) t))) ≤
      reward F D - reward F C by
    rw [pay_const_mul, pay_add, ← reward, g.reward_bump iy, pay_rung] at this
    simp only [k, inf_eq_right.mpr ib, bot_inf_eq, sub_self, sub_zero] at this
    linarith only [this]
  rw [reward_sub]
  refine ((ladder_rung B (s-a)).pair (g.bump_ok s)).pay_le_nonneg f
    (Prod.ext (rung_of_le B (sub_nonneg.mpr hs)) (g.floor low (by linarith : 0-s ≤ -a))) nn
    (fun p => w * (len (p.2 ⊓ I) + k p.1))
    (fun N => len (N ⊓ D) - len (N ⊓ C)) (by simp [k]) (fun t _ => ?_)
  rcases le_or_gt t (s-a) with ht|ht
  · rw [rung_of_le B ht, bump, g.floor low (by linarith), inf_eq_right.mpr iy]
    simpa [k, inf_eq_right.mpr ib] using shallow t ht
  · simpa [k, ceil_rung B _ ht, bump] using deep t ht

/-- Certification for either of the inclusions giving a lower
estimate on the score gain. Here `E` is an error step. -/
theorem certify (cd : C ≤ D) (V E N R : S.Cut)
    (ec : E ≤ C) (en : E ≤ N) (rd : R ≤ D) (rn : R ≤ N) (rv : R ≤ V ⊔ E) :
    gap R C ≤ len (N ⊓ (D ⊓ V)) - len (N ⊓ (C ⊓ V)) := by
  rw [inf_delta_inf N V cd]
  -- The error lies below C, so adjoining it does not increase the gap.
  refine (gap_mono_left (le_inf (le_inf rn rd) rv) C).trans ?_
  rw [← inf_sup_assoc_of_le _ (le_inf en (ec.trans cd)), inf_assoc]
  exact (gap_mono_left (sup_le_sup le_rfl ec) C).trans_eq (gap_sup ..)

variable [S.Complete]

theorem reward_pair {x : S.NFlag} {M : S.Ob}
    (hx : x.Simple) (h : x.host = M) {U} (hu : U ≤ M.full) :
    reward x.cut U = M.rk * x.pair (M.indic U) :=
  hx.pay_inf h hu

end OAI.NumberTheory.BSD.RADCOM.C14
