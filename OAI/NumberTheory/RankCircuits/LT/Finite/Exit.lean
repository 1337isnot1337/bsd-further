/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Paired
public import OAI.NumberTheory.RankCircuits.LT.Finite.Law

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : Spot K (some p))

private lemma far_brass (m k n : ℕ) (hm : 0 < m) (le : n ≤ m)
    (x y : v.F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (p.val : ℝ)^n * ‖(v.brass m k (x,y)).2‖ ≤ ‖(v.brass m k (x,y)).1‖^2 := by
  let a := (p.val : v.F)^k * (p.val : v.F)^m * x
  let b := (p.val : v.F)^k * y
  have na : ‖a‖ = ‖(p.val : v.F)‖^k * ‖(p.val : v.F)‖^m := by simp [a,hx]
  have nb : ‖b‖ = ‖(p.val : v.F)‖^k := by simp [b,hy]
  have lt : ‖a‖ < ‖b‖ := by
    rw [na,nb]
    exact mul_lt_of_lt_one_right (pow_pos v.norm_p_pos _)
      (pow_lt_one₀ v.norm_p_pos.le v.norm_p_lt_one hm.ne')
  change _ * ‖a * b‖ ≤ ‖a + b‖ ^ 2
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le]
  have lp : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ lp.le le) (norm_nonneg _)).trans ?_
  rw [norm_mul, sq, ← mul_assoc, na, nb, mul_comm (_^k) (_^m), ← mul_assoc,
    norm_p, inv_pow, mul_inv_cancel₀ (pow_pos (one_pos.trans lp) _).ne', one_mul]

private lemma far_stamp {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
    {m k n : ℕ} (hn : 0 < n) (le : n ≤ m)
    {a b : GL2 v.F} (ha : a ∈ v.iw) (hb : b ∈ v.iw) :
    let z := stamp s d (a * v.leadD m k * b)
    (p.val : ℝ) ^ n * ‖z.2‖ ≤ ‖z.1‖ ^ 2 := by
  obtain ⟨x, hx, eq⟩ := h.exists_lower_same_stamp m k (hn.trans_le le) ha hb
  obtain ⟨ha', hd'⟩ := v.iw_diagonal hx.1
  have unit (y : v.F) (hy : ‖y‖ = 1) (i : ℕ) : ‖bfold s i y‖ = 1 := by
    induction i generalizing y with
    | zero => simp [bfold_zero]
    | succ i ih =>
      rw [bfold_succ', norm_mul, hy, one_mul]
      exact ih _ ((h.norm y).trans hy)
  dsimp only
  rw [eq, v.lower_stamp _ _ _ _ (v.flap_zero.mp hx).2]
  have bound := le.trans (Nat.le_mul_of_pos_left m h.pos)
  exact v.far_brass _ _ _ (hn.trans_le bound) bound _ _ (unit _ ha' d) (unit _ hd' d)

-- Both summands of CI are supported on double cosets with diagonal exponent at least n.
private lemma CI_escape {s : v.F →+* v.F} {d : ℕ} (h : v.Ratchet s d)
    {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (P : GL2 (Ade K) → Prop)
    (test : ∀ x, (p.val : ℝ) ^ n * ‖(stamp s d x).2‖ ≤ ‖(stamp s d x).1‖ ^ 2 →
      P (v.place.postG x)) :
    (v.CI r n).Within {g | Rooted {v.place} g ∧ P g} := by
  have support (m k) (le : n ≤ m) :
      (v.liftSprint m k).Within {g | Rooted {v.place} g ∧ P g} := by
    have coset := ((sub_within v.iw).mul (within_point (v.leadD m k))).mul (sub_within v.iw)
    apply (coset.push v.place.postG).mono
    rintro _ ⟨_, ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩, rfl⟩
    exact ⟨fun z hz => Place.readG_postG_of_ne hz _, test _ (v.far_stamp h hn le ha hb)⟩
  rw [CI_lift]
  have scale (m) : m ≤ r * m := Nat.le_mul_of_pos_left _ hr
  exact ((support _ _ ((Nat.le_add_right n 2).trans (scale _))).smul _).sub
    ((support _ _ (scale n)).smul _)

end Spot

namespace Flight
open GL2 Amp

variable
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (t : Flight K L)
  {p : Nat.Primes}
  {v : Spot K (some p)} {w : Spot L (some p)} (h : w.under t.i = v) (hs : ¬ t.Split v)

include h hs

lemma escape_down (n : ℕ) (hn : 0 < n) :
    (v.CI t.d n).Within {g | Rooted {v.place} g ∧ w.Far n (t.castDown g)} := by
  refine v.CI_escape v.ratchet_id t.prime.pos hn (fun g => w.Far n (t.castDown g)) ?_
  intro x hx
  rw [t.castDown_post h hs, traceDet_map]
  simpa [Spot.Far, Place.plate, stamp_one] using hx

lemma escape_up (n : ℕ) (hn : 0 < n) :
    (w.CI 1 n).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)} := by
  refine w.CI_escape (t.inert_ratchet h hs) one_pos hn (fun g => w.Far n (t.castUp g)) ?_
  intro x hx
  rw [t.castUp_post h hs]
  simpa [Spot.Far, Place.plate] using hx

end Flight

end OAI.NumberTheory.RankCircuits.LT
