/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Link.Width
public import Mathlib.Data.Nat.Log
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# Width geometry for the comparison in the rotation operation

We want a new width variable acting as b instead of x, in the regime of
a long link offset N(a-x)². By square completion we can also view this as
a point on a link ray over an old width (minus a small debit). On the ray
one can go down arbitrarily many doublings. There is a plan for comparing
the low point back to the old width plus a cheap test factor, by a single
rank-one step.

Normalizer chosen with slack so the comparison spectators can always be
padded up to rank one.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Filter Topology LinkRay
open QMat (unitRow)

structure Geo where
  x : ℕ
  a : ℕ
  b : ℕ
  color : color x = color a

namespace Geo
variable (g : Geo)

def N (n : ℕ) : ℚ := (n + 1) ^ 2
def Z (n : ℕ) : ℚ := (n + 1) * (n + 2)
def normalize (n : ℕ) : ℝ := (Z n : ℝ)⁻¹
def fee (c : ℚ) (n : ℕ) : ℚ := N n + c
def debit (c : ℚ) (n : ℕ) : ℚ := c ^ 2 / fee c n

def ray (c : ℚ) (n : ℕ) : LinkRay := ⟨g.x, g.a, g.b, N n / fee c n, c⟩

def offset (n : ℕ) : HMat ℕ := N n • (unitRow g.a - unitRow g.x).sq

/--
If d is a width with x-axis split off at width c, move x to b and
add the link offset.
-/
def move (d : HMat ℕ) (c : ℚ) (n : ℕ) : HMat ℕ := d - c • axis g.x + c • axis g.b + g.offset n

def old (d : HMat ℕ) (c : ℚ) (n : ℕ) : HMat ℕ := d + (- debit c n) • axis g.x

def atRay (d : HMat ℕ) (c : ℚ) (n : ℕ) (t : ℚ) : HMat ℕ := (g.ray c n).point (g.old d c n) t

theorem N_pos (n) : 0 < N n := by unfold N; positivity
theorem Z_pos (n) : 0 < Z n := by unfold Z; positivity
theorem normalize_pos (n) : 0 < normalize n := inv_pos.mpr (by exact_mod_cast Z_pos n)

theorem fee_lt (c : ℚ) : ∀ᶠ n in atTop, fee c n < Z n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)]
    with n hn
  unfold fee Z N
  linarith

theorem N_tendsto : Tendsto N atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem fee_tendsto (c) : Tendsto (fee c) atTop atTop := tendsto_atTop_add_const_right _ _ N_tendsto

theorem Z_tendsto : Tendsto Z atTop atTop :=
  tendsto_atTop_mono' _ ((fee_lt 0).mono fun _ h => h.le) (fee_tendsto 0)

theorem normalize_tendsto : Tendsto normalize atTop (𝓝 0) := by
  unfold normalize
  simpa [Function.comp_def] using
    (Rat.continuous_coe_real.tendsto 0).comp Z_tendsto.inv_tendsto_atTop

theorem ratioN_tendsto : Tendsto (fun n => (N n : ℝ) * normalize n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  rw [show (𝓝 (1 : ℝ)) = 𝓝 (1 - 0) by simp]
  apply (tendsto_const_nhds.sub ht).congr
  intro n
  unfold N normalize Z
  push_cast
  field_simp
  ring

theorem ratio_tendsto (c) : Tendsto (fun n => (fee c n : ℝ) * normalize n) atTop (𝓝 1) := by
  simpa only [fee, Rat.cast_add, add_mul, mul_zero, add_zero] using
    ratioN_tendsto.add (normalize_tendsto.const_mul (c : ℝ))

theorem debit_tendsto (c) : Tendsto (debit c) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (fee_tendsto c)

theorem old_mem {S : Finset ℕ} {D} (h : Pen.Domain S D) (hx : g.x ∈ S) {d} (hd : d ∈ D) (c)
    : ∀ᶠ n in atTop, g.old d c n ∈ D :=
  (show Tendsto (fun n => - debit c n) atTop (𝓝 0) by simpa using (debit_tendsto c).neg).eventually
    (eventually_axis h hx hd)

variable {c : ℚ}

theorem fee_pos (hc : 0 < c) (n) : 0 < fee c n := add_pos (N_pos n) hc
theorem debit_pos (hc : 0 < c) (n) : 0 < debit c n := div_pos (by positivity) (fee_pos hc n)

/-- Square completion. -/
theorem atRay_fee (hc : 0 < c) (d n) : g.atRay d c n (fee c n) = g.move d c n := by
  unfold atRay old move point base dir test offset ray axis
  dsimp only
  rw [QMat.sq_sub, QMat.sq_sub, QMat.sq_rat_smul, QMat.cross_rat_smul, QMat.sq_unitRow,
    QMat.sq_unitRow]
  have hk : fee c n * (N n / fee c n) = N n := mul_div_cancel₀ _ (fee_pos hc n).ne'
  have hs : fee c n * (N n / fee c n) ^ 2 = debit c n - c + N n := by
    have h := fee_pos hc n
    unfold debit
    field_simp
    unfold fee
    ring
  rw [smul_sub (fee c n), smul_add (fee c n), smul_smul, smul_smul, hk, hs]
  unfold fee
  module

/-- A comparison plan, independent of the modules being compared. -/
structure Plan where
  depth : ℕ
  price : ℚ
  delta : HMat ℕ

instance : Inhabited Plan := ⟨⟨0, 0, 0⟩⟩

def Plan.count (p : Plan) : ℕ := 2 ^ p.depth

def Plan.start (p : Plan) (c : ℚ) (n : ℕ) : ℚ := fee c n / 2 ^ p.depth

theorem Plan.start_pos (p : Plan) (hc : 0 < c) (n) : 0 < p.start c n :=
  div_pos (fee_pos hc n) (by positivity)

structure Plans (c : ℚ) (n : ℕ) (p : Plan) : Prop where
  price_pos : 0 < p.price
  step : p.delta.Step
  large : n ≤ p.count
  cheap : (p.count : ℝ) * p.price * normalize n ≤ 1
  compare (d) : g.atRay d c n (p.start c n) + p.delta = d + (g.ray c n).test p.price

private theorem compare_aux
    (d)
    (c : ℚ) (n : ℕ) (u τ r w : ℚ) (hτ : τ = debit c n - u * (g.ray c n).k ^ 2)
    (hw : τ * w = u * (g.ray c n).k) (hr : τ * w ^ 2 = r - u)
    : g.atRay d c n u + τ • (unitRow g.x + w • unitRow g.a).sq = d + (g.ray c n).test r := by
  rw [QMat.sq_add, QMat.sq_rat_smul, QMat.cross_rat_smul, QMat.cross_comm, smul_add, smul_add,
    smul_smul, smul_smul, hw, hr, hτ]
  unfold atRay old point base test dir ray axis
  dsimp only
  simp only [QMat.sq_sub, QMat.sq_rat_smul, QMat.cross_rat_smul, QMat.sq_unitRow]
  module

/-- For 0 < fee < Z and positive debit, a loss below this margin leaves
the total price `fee * debit / (debit - loss)` below Z. -/
def slack (c : ℚ) (n : ℕ) := debit c n - fee c n * debit c n / Z n

/-- The exponent of the next power of two above n and the rounded cost threshold. -/
def depth (c : ℚ) (n : ℕ) :=
  Nat.log 2 (max n ⌈fee c n * (g.ray c n).k ^ 2 / slack c n⌉₊) + 1

def plan (c : ℚ) (n : ℕ) : Plan :=
  let k := (g.ray c n).k
  let u := fee c n / 2 ^ g.depth c n
  let τ := debit c n - u * k ^ 2
  let w := u * k / τ
  ⟨g.depth c n, u * (debit c n / τ), τ • (unitRow g.x + w • unitRow g.a).sq⟩

theorem plans (hc : 0 < c) : ∀ᶠ n in atTop, g.Plans c n (g.plan c n) := by
  filter_upwards [fee_lt c] with n hfee
  have hf := fee_pos hc n
  have hd := debit_pos hc n
  have hz := Z_pos n
  let k := (g.ray c n).k
  let m := g.depth c n
  let u := fee c n / 2 ^ m
  let τ := debit c n - u * k ^ 2
  let r := u * (debit c n / τ)
  let w := u * k / τ
  have hu : 0 < u := div_pos hf (by positivity)
  have hs : 0 < slack c n := by
    rw [slack, sub_pos, div_lt_iff₀ hz, mul_comm (debit c n)]
    exact mul_lt_mul_of_pos_right hfee hd
  have count : max n ⌈fee c n * k ^ 2 / slack c n⌉₊ < 2 ^ m :=
    Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨large, threshold⟩ := max_lt_iff.mp count
  -- The loss u k² is below the slack, so τ covers the required fraction of the debit.
  have loss : u * k ^ 2 < slack c n := by
    unfold u
    rw [div_mul_eq_mul_div, div_lt_iff₀' (by positivity), ← div_lt_iff₀ hs]
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast threshold)
  have cover : fee c n * debit c n / Z n < τ := lt_sub_comm.mp loss
  have hpos := (div_pos (mul_pos hf hd) hz).trans cover
  refine ⟨?_, ?_, large.le, ?_, ?_⟩
  · exact mul_pos hu (div_pos hd hpos)
  · have hx : (unitRow g.x).Ray (OAI.NumberTheory.BSD.RADCOM.color g.a) := by
      rw [← g.color]; exact .unitRow _
    exact (HMat.Step.sq (hx.add ((QMat.Graded.unitRow _).rat_smul w))).rat_smul hpos.le
  · change ((2 ^ m : ℕ) : ℝ) * r * _ ≤ 1
    rw [normalize, ← div_eq_mul_inv, div_le_one (by exact_mod_cast Z_pos n)]
    have : (2 : ℚ) ^ m * r ≤ Z n := by
      unfold r u
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℚ) ^ m ≠ 0)]
      rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm (Z n)]
      exact ((div_lt_iff₀ hz).mp cover).le
    exact_mod_cast this
  · intro d
    apply compare_aux g d c n u τ r w rfl (mul_div_cancel₀ _ hpos.ne')
    unfold w r
    field_simp
    unfold τ
    ring

end Geo
end OAI.NumberTheory.BSD.RADCOM.Rot
