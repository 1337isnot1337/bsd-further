/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Dab
public import OAI.NumberTheory.RankCircuits.XL.Seed.Tuned

import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy
import Mathlib.Data.ZMod.QuotientGroup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Filter NumberField

def pass (K : Type) [Field K] [NumberField K] : Scoreline := fun g ↦
  ∑ a : Emb K, if g • a = a then (1 : ℂ) else 0

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes)

private lemma period (killed : ∀ g ∈ wild p, ∀ a : Emb K, loc p g • a = a)
    (a : Emb K) (n : ℕ) : loc p (tau p)^n • a = a ↔ (post p a).e ∣ n := by
  rw [MulAction.pow_smul_eq_iff_minimalPeriod_dvd, MulAction.minimalPeriod_eq_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    generated_orbit (tau_mem p) (inertia_generates p) killed, (post_spec p).inertia_count]

lemma sum_post (f : V K → ℂ) :
    ∑ a, f (post p a) = ∑ v ∈ above K p, (v.e*v.f : ℂ) * f v := by
  rw [← Finset.sum_fiberwise_of_maps_to'
    (fun a _ ↦ mem_above.mpr (post_p p a))]
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_coe_finset]
  simp only [Finset.coe_filter, Finset.mem_univ,true_and,
    (post_spec p).count _ (mem_above.mp hv),Nat.cast_mul]

private lemma relative_hits (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (h : d ∣ n) :
    (∑ i ∈ Finset.range n, if d ∣ i then (1:ℂ) else 0)/n = 1/d := by
  obtain ⟨k,rfl⟩ := h
  have e : (Finset.range (d*k)).filter (d ∣ ·) = (Finset.range k).image (d * ·) := by
    ext
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨l,x,rfl⟩
      exact ⟨x,(Nat.mul_lt_mul_left hd).mp l,rfl⟩
    · rintro ⟨x,l,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr l,dvd_mul_right ..⟩
  rw [← Finset.sum_filter,e,Finset.sum_image (fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hd),
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    div_eq_div_iff (Nat.cast_ne_zero.mpr hn.ne' : ((d*k : ℕ) : ℂ) ≠ 0)
      (Nat.cast_ne_zero.mpr hd.ne'),Nat.cast_mul]
  ring

theorem bill_pass
    {G : Type} [Group G]
    {π : GQ →* G} (small : ∀ g, π g = 1 → ∀ a : Emb K, g • a = a)
    {r} (h : mugshot π p r)
    : r (pass K) = padicValRat p (different K).norm := by
  obtain ⟨wild, n, hn, fresh, e, rfl⟩ := h
  have per := period p (fun g hg ↦ small _ (wild g hg))
  have dvd (a : Emb K) : (post p a).e ∣ n := (per a n).mp (small _ (by rw [map_pow, e]) a)
  simp only [charge, pass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, ↓ reduceIte, per]
  rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
  simp_rw [fun a ↦ relative_hits n _ hn (post p a).e_pos (dvd a)]
  rw [sum_post p (fun v : V K ↦ 1 - 1 / (v.e : ℂ)), norm_order, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have tame : ¬ v.p.val ∣ v.e := by
    obtain ⟨a, rfl⟩ := send (mem_above.mp hv)
    rw [post_p]
    exact fun d ↦ fresh (d.trans (dvd a))
  rw [different_tame _ tame]
  push_cast
  have nz : (v.e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr v.e_pos.ne'
  field_simp
