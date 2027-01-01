/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
import OAI.NumberTheory.OrbitComparison

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology

namespace Flight

open IsUltrametricDist
variable
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (t : Flight K L)
  {p : Nat.Primes} (good : Good L p)
  {v : Spot K (some p)}
include good

lemma lt_of_good : t.d < p.val :=
  lt_of_le_of_lt (by rw [t.finrank]; exact Nat.le_mul_of_pos_left _ Module.finrank_pos)
    good.large

lemma norm_d_of_good (w : Spot L (some p)) : ‖(t.d : w.F)‖ = 1 := by
  rw [← map_natCast (algebraMap (Ground (some p)) w.F), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr
    ((p.prop.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt t.prime.pos (t.lt_of_good good))))

private lemma separates (w : Spot L (some p)) (s : w.F ≃+* w.F)
    (per : s ^ t.d = 1) (hne : s ≠ 1) (norm : ∀ x, ‖s x‖ = ‖x‖) :
    ∃ x, ‖x‖ = 1 ∧ ‖x - s x‖ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ‖x - s x‖ = 1 := by
    obtain ⟨x,hx⟩ := not_forall.mp (mt RingEquiv.ext hne)
    obtain ⟨n,en⟩ := good.norm_zpow w (sub_ne_zero.mpr (show x ≠ s x from Ne.symm hx))
    refine ⟨x / (p.val : w.F)^n, ?_⟩
    rw [map_div₀, map_zpow₀, map_natCast, ← sub_div, norm_div, norm_zpow, en,
      div_self (ne_of_gt (zpow_pos w.norm_p_pos _))]
  let y := x - s x
  refine ⟨y, hx, le_antisymm ?_ ?_⟩
  · rw [sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (max_le hx.le (by rw [norm_neg, norm]; exact hx.le))
  by_contra! hy
  -- Modulo the open unit ball, s fixes the displacement from x to s x.
  let close (a b : w.F) := ‖a - b‖ < 1
  have refl (a : w.F) : close a a := by
    simp [close]
  have trans {a b c} (hab : close a b) (hbc : close b c) : close a c := by
    unfold close
    rw [← sub_add_sub_cancel a b c]
    exact (norm_add_le_max ..).trans_lt (max_lt hab hbc)
  have translate {a b} (h : close a b) (c : w.F) : close (a + c) (b + c) := by
    simpa only [close, add_sub_add_right_eq_sub] using h
  have preserve {a b} (h : close a b) : close (s a) (s b) := by
    unfold close
    rw [← map_sub, norm]
    exact h
  have fixed : close (s (-y)) (-y) := by
    unfold close
    rw [map_neg, neg_sub_neg]
    exact hy
  have step : close (s x) (x + -y) := by
    rw [← sub_eq_add_neg, show x - y = s x from sub_sub_cancel x (s x)]
    exact refl _
  have period : s^[t.d] x = x := by
    rw [← RingAut.coe_pow, per, RingAut.one_apply]
  have h := orbit_compare_add close refl trans translate s preserve fixed step t.d
  unfold close at h
  rw [period, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, nsmul_eq_mul, norm_mul,
    t.norm_d_of_good good, norm_neg, one_mul] at h
  exact h.ne hx

lemma localJob_separates {w : Spot L (some p)} (h : w.under t.i = v) (hs : ¬ t.Split v)
    (i : ℕ) (hi : i ∈ Set.Ioo 0 t.d) :
    ∃ x : w.F, ‖x‖ = 1 ∧ ‖x - (t.localJob h hs)^[i] x‖ = 1 := by
  let s := t.localσ h hs
  have hp (j : ℕ) (x : w.F) :
      (t.localJob h hs)^[j] x = (s^j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      exact (t.localσ_apply h hs _).symm
  simp_rw [hp]
  have ord : orderOf s = t.d := t.localσ_order h hs
  apply t.separates good
  · rw [pow_right_comm, ← ord, pow_orderOf_eq_one, one_pow]
  · intro e
    exact Nat.not_dvd_of_pos_of_lt hi.1 hi.2 (ord ▸ orderOf_dvd_of_pow_eq_one e)
  · intro x
    rw [← hp]
    exact (Function.Semiconj.iterate_right
      (show Function.Semiconj norm (t.localJob h hs) id from fun _ => Spot.map_norm ..) i x).trans (by simp)

end Flight

end OAI.NumberTheory.RankCircuits.LT
