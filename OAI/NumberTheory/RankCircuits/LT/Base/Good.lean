/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
public import OAI.NumberTheory.RankCircuits.XL.North.Chill
import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

lemma good_late (K : Type) [Field K] [NumberField K] : ∀ᶠ p in cofinite, Good K p := by
  filter_upwards [cofinite_large (Module.finrank ℚ K), glassy K] with p hp h
  exact ⟨hp, h⟩

lemma Good.under (h : Good L p) (f : K →+* L) : Good K p where
  large := by
    rw [← Emb.card]
    refine lt_of_le_of_lt ?_ h.large
    rw [← Emb.card]
    exact Fintype.card_le_of_surjective (Emb.comp · f) (fun a => a.extend f)
  fixed := Glassy.below h.fixed f

namespace Spot
variable (v : Spot K (some p))

lemma norm_p : ‖(p.val : v.F)‖ = (p.val : ℝ)⁻¹ := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p p

lemma norm_p_pos : 0 < ‖(p.val : v.F)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.prop.ne_zero)

lemma norm_p_lt_one : ‖(p.val : v.F)‖ < 1 := by
  rw [← v.norm_embed, map_natCast]
  exact North.norm_p_lt_one p

lemma pi_mass : v.mass v.pi = (v.size : ℝ)⁻¹ := by
  simp [mass, size, norm_p]

lemma one_lt_size : 1 < v.size :=
  one_lt_pow₀ p.prop.one_lt v.deg_pos.ne'

end Spot

namespace Good
variable (h : Good K p) (v : Spot K (some p))
include h

lemma inertia_embed (x : v.F) : ∀ g ∈ inertia p, g (v.embed x) = v.embed x := by
  intro g hg
  obtain ⟨x,rfl⟩ := v.read_surjective x
  rw [Spot.embed_read]
  simpa only [airLoc_some, h.fixed g hg] using (x.equiv g v.rep).symm

lemma norm_zpow {x : v.F} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = ‖(p.val : v.F)‖ ^ n := by
  simp only [← v.norm_embed, map_natCast]
  exact unram_zpow ((map_ne_zero _).mpr hx) (h.inertia_embed v x)

lemma factor (x : v.Fˣ) :
    ∃ (n : ℤ) (u : v.Fˣ), ‖(u : v.F)‖ = 1 ∧ x = v.pi ^ n * u := by
  obtain ⟨n,hn⟩ := h.norm_zpow v x.ne_zero
  exact ⟨n,x / v.pi ^ n, by simp [← hn], by simp⟩

lemma bound {x : v.F} : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(p.val : v.F)‖ := by
  refine ⟨?_, fun hx => hx.trans_lt v.norm_p_lt_one⟩
  simp only [← v.norm_embed, map_natCast]
  exact unram_bound (h.inertia_embed v x)
