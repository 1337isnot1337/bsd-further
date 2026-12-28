/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy
import Mathlib.Data.ZMod.QuotientGroup

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

namespace Good
variable (h : Good K p)
include h

/-- Each spot fiber is one Frobenius orbit, so its cardinal is the period. -/
lemma fix_iff (a : Emb K) (m : ℕ) :
    loc p (frob p) ^ m • a = a ↔ (Spot.of (some p) a).deg ∣ m := by
  have e : MulAction.orbit (Subgroup.zpowers (loc p (frob p))) a =
      ((Spot.of (some p) a).fiber : Set (Emb K)) := by
    rw [Glassy.orbit h.fixed]
    ext b
    rw [Finset.mem_coe, Spot.mem_fiber, eq_comm, Spot.of_eq]
    rfl
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd, MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, e, Set.ncard_coe_finset, Spot.deg]

lemma fix_deg (a : Emb K) : loc p (frob p) ^ (Spot.of (some p) a).deg • a = a :=
  (h.fix_iff _ _).mpr dvd_rfl

end Good

namespace Flight

variable (t : Flight K L) (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
include good

lemma split_iff_fix (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    t.Split v ↔ loc p (frob p) ^ v.deg • b = b := by
  rw [good.fix_iff, t.deg (v:=v) (by rwa [Spot.under_of]), stretch]
  split
  · simpa
  · rename_i hs
    simp only [hs, false_iff]
    exact Nat.not_dvd_of_pos_of_lt v.deg_pos (lt_mul_of_one_lt_right v.deg_pos t.prime.one_lt)
