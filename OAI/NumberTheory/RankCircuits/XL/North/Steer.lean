/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Squall
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Group

/-! # Coprime affine actions and gentle conjugacy -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section affine

variable {G : Type*} [Group G]

lemma conjugate_coprime (H : Subgroup G) [Finite H] [H.Normal]
    (a b : G) (hd : a/b ∈ H) (n : ℕ) (hn : 0 < n) (ha : a^n = 1) (hb : b^n = 1)
    (hc : n.Coprime (Nat.card H)) : ∃ x ∈ H, x*b*x⁻¹ = a := by
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    obtain rfl | h1 := eq_or_ne n 1
    · rw [pow_one] at ha hb
      exact ⟨1, H.one_mem, by simp [ha, hb]⟩
    obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    rw [Nat.coprime_mul_iff_left] at hc
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hd' : a ^ q / b ^ q ∈ H := by
      rw [← QuotientGroup.eq_iff_div_mem, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
        QuotientGroup.eq_iff_div_mem.mpr hd]
    obtain ⟨u, hu, he⟩ := ih m (lt_mul_of_one_lt_left hm hq.one_lt) _ _ hd' hm
      (by rwa [← pow_mul]) (by rwa [← pow_mul]) hc.2
    -- Conjugators of the q-th powers form a coset of the centralizer in H.
    let S := {x : G | x ∈ H ∧ a ^ q * x = x * b ^ q}
    let C := H ⊓ Subgroup.centralizer {b ^ q}
    let e : C ≃ S := (Equiv.mulLeft u).subtypeEquiv fun x => by
      change x ∈ H ∧ x ∈ Subgroup.centralizer {b ^ q} ↔
        u * x ∈ H ∧ a ^ q * (u*x) = u*x * b ^ q
      rw [Subgroup.mem_centralizer_singleton_iff, H.mul_mem_cancel_left hu,
        ← mul_assoc, ← mul_inv_eq_iff_eq_mul.mp he, mul_assoc, mul_assoc, mul_right_inj, eq_comm]
    have : Finite C := Set.Finite.to_subtype ((Set.toFinite (H : Set G)).subset inf_le_left)
    let := Fintype.ofFinite C
    let := Fintype.ofEquiv C e
    have dvd : Fintype.card S ∣ Nat.card H := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e]
      exact Subgroup.card_dvd_of_le inf_le_left
    -- On this coset x ↦ a*x*b⁻¹ has order dividing q, so it has a fixed point.
    let g := (Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)
    let f : Equiv.Perm S := Equiv.Perm.subtypePermOfFintype g (p := fun x => x ∈ S) (by
      rintro x ⟨hx, h⟩
      change a*x*b⁻¹ ∈ H ∧ a^q * (a*x*b⁻¹) = a*x*b⁻¹ * b^q
      constructor
      · rw [show a*x*b⁻¹ = a/b * (b*x*b⁻¹) by rw [div_eq_mul_inv]; group]
        exact H.mul_mem hd (Subgroup.Normal.conj_mem inferInstance _ hx b)
      · convert congrArg (fun y => a*y*b⁻¹) h using 1 <;> group)
    have hpe : f ^ q ^ 1 = 1 := by
      rw [pow_one]
      ext x : 1
      have power (i : ℕ) : ((f ^ i) x).val = a^i * x.val * (b^i)⁻¹ := by
        induction i with
        | zero => simp
        | succ i hi =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          change a * ((f ^ i) x).val * b⁻¹ = _
          rw [hi]
          group
      exact Subtype.ext (by rw [power, x.2.2, mul_inv_cancel_right]; rfl)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime
      (fun d => hq.coprime_iff_not_dvd.mp hc.1 (d.trans dvd)) hpe
    have h : a * x.val * b⁻¹ = x.val := congrArg Subtype.val hx
    exact ⟨x, x.2.1, mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp h).symm⟩

end affine

variable {p} {a b : GLoc p}

private lemma gentle_close (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p)
    (N : OpenNormalSubgroup (GLoc p)) :
    ∃ x ∈ wild p, (x*b*x⁻¹)/a ∈ N := by
  let ρ := QuotientGroup.mk' N.toSubgroup
  let H := (wild p).map ρ
  have : H.Normal := Subgroup.Normal.map inferInstance ρ (QuotientGroup.mk'_surjective _)
  have hc : Continuous ρ := QuotientGroup.continuous_mk
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (wild_image_pro_p ρ hc)
  obtain ⟨n,hn,hna⟩ := ha.image ρ hc
  obtain ⟨m,hm,hmb⟩ := hb.image ρ hc
  obtain ⟨_,⟨x,hx,rfl⟩,e⟩ := conjugate_coprime H (ρ a) (ρ b)
    ⟨_,hd,map_div ρ a b⟩ (n*m)
    (Nat.mul_pos (Nat.pos_of_ne_zero (level_ne_zero hn)) (Nat.pos_of_ne_zero (level_ne_zero hm)))
    (by rw [pow_mul,hna,one_pow])
    (by rw [mul_comm,pow_mul,hmb,one_pow]) (by
      show Nat.Coprime (n*m) (Nat.card ((wild p).map ρ))
      rw [hk]
      apply Nat.Coprime.pow_right
      exact (p.2.coprime_iff_not_dvd.mpr (by rwa [p.2.dvd_mul,not_or, and_iff_left hm])).symm)
  refine ⟨x,hx,(QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp ?_⟩
  change ρ _ = 1
  rw [map_div,map_mul,map_mul,map_inv,e,div_eq_mul_inv,mul_inv_cancel]

lemma gentle_conjugate (ha : Gentle a) (hb : Gentle b) (hd : a/b ∈ wild p) :
    ∃ x ∈ wild p, x*b*x⁻¹ = a := by
  let S := Set.range fun x : wild p => (x.val*b*x.val⁻¹)/a
  have hc : IsClosed S := (isCompact_range (by fun_prop)).isClosed
  have hone : (1 : GLoc p) ∈ S := by
    by_contra h
    obtain ⟨N,hN⟩ := gal_small_normal (hc.isOpen_compl.mem_nhds h)
    obtain ⟨x,hx,e⟩ := gentle_close ha hb hd N
    exact hN e ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨x,hx⟩ := hone
  exact ⟨x,x.2,div_eq_one.mp hx⟩

lemma Gentle.pow (ha : Gentle a) (m : ℕ) : Gentle (a^m) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha x
  exact ⟨n,hn,by rw [pow_right_comm]; exact gal_pow_all e m⟩

lemma Gentle.conj (ha : Gentle a) (f : GLoc p) : Gentle (f*a*f⁻¹) := by
  intro x
  obtain ⟨n,hn,e⟩ := ha (f⁻¹ x)
  exact ⟨n,hn,by rw [conj_pow,AlgEquiv.mul_apply,AlgEquiv.mul_apply,e]; simp⟩

lemma pair_spec (p : Nat.Primes) : PairSpec p (frob p) (tau p) := by
  obtain ⟨t,ht,hg,he⟩ := gentle_tide p
  obtain ⟨f,hf⟩ := exists_froben p
  obtain ⟨x,hx,e⟩ := gentle_conjugate (hg.pow (p : ℕ)) (hg.conj f)
    (div_wild ((inertia p).pow_mem ht _) (Subgroup.Normal.conj_mem inferInstance t ht f)
      (fun n _ => by rw [tame_pow ht,hf.tame_conj ht]))
  apply pair_spec_of_exists
  refine ⟨x*f,t,?_,ht,hg,?_,?_⟩
  · apply (air_eq_drift p).mp
    rw [map_mul, (air_eq_one p).mpr (wild_le_inertia p hx),one_mul,(air_eq_drift p).mpr hf]
  · intro n hn y hy
    rw [tame_action ht hn hy,he n hn,
      root_one (via_primitive p (level_ne_zero hn)).pow_eq_one]
  · rw [← e]
    group
