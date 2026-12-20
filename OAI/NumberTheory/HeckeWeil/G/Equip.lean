/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Match
public import OAI.NumberTheory.HeckeWeil.G.Durable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Finset
open scoped BigOperators

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {h : HeightFn S}

namespace Proto

variable (H : Proto T h)

/-- Packets can be matched on powers with O(√n) squared distance,
padding with zero-cost packets. -/
def Tracks (H : Proto T h) (p q : Packet S.X) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, ∃ (A : S.F) (x y : S.X A) (r s : Packet S.X),
    H.price r = 0 ∧ H.price s = 0 ∧
    packet x = n • p + r ∧ packet y = n • q + s ∧
    dist x y ^ 2 ≤ √n * K

namespace Tracks
variable {H} {p q : Packet S.X}

lemma symm (t : H.Tracks p q) : H.Tracks q p := by
  obtain ⟨K, t⟩ := t
  refine ⟨K, fun n => ?_⟩
  obtain ⟨A, x, y, r, s, hr, hs, hx, hy, d⟩ := t n
  exact ⟨A, y, x, s, r, hs, hr, hy, hx, by rwa [dist_comm]⟩

lemma le (t : H.Tracks p q) : H.price p ≤ H.price q := by
  by_contra! bad
  obtain ⟨a, ha, hp⟩ := WT.between bad
  obtain ⟨b, hq, hb⟩ := WT.between ha
  obtain ⟨C, -, cost⟩ := H.durable hp
  obtain ⟨K, t⟩ := t
  -- Comparing the cost gap against the tracking bound.
  have g : 0 < a - b := sub_pos.mpr (WithTop.coe_lt_coe.mp hb)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C ^ 2 * K / (a - b) ^ 2))
  obtain ⟨hn, e⟩ := max_lt_iff.mp hn
  obtain ⟨A, x, y, r, s, -, hs, hx, hy, d⟩ := t (n ^ 2)
  have e₁ := cost (n ^ 2) r x y hx
  change _ ≤ h y at e₁
  rw [← H.price_packet, hy, map_add, hs, add_zero, map_nsmul, ← WT.cast_nat_mul] at e₁
  have e₂ := e₁.trans (WT.mul_le (by positivity) hq.le)
  rw [← WithTop.coe_mul, WithTop.coe_le_coe] at e₂
  rw [Nat.cast_pow, Real.sqrt_sq hn.le] at d e₂
  have e₃ : n * (a - b) ≤ C * dist x y := by
    rw [dist_comm]
    apply le_of_mul_le_mul_left _ hn
    linarith
  have e₄ := pow_le_pow_left₀ (by positivity) e₃ 2
  rw [mul_pow C] at e₄
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg C),
    mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos g)).mp e) hn]

lemma eq (t : H.Tracks p q) : H.price p = H.price q := le_antisymm t.le t.symm.le

end Tracks

variable {A : S.F}

lemma tracks_stack (I : Slots) (x : I → S.X A) :
    H.Tracks (Fintype.card I • packet (stack I x)) (∑ i, packet (x i)) := by
  refine ⟨√(Fintype.card I) * ∑ i, size (G.dev (x i)) ^ 2, ?_⟩
  intro n
  obtain ⟨D, y, J, t, ey, d⟩ := Match.stack_words I x (fun i => center_dev _) n
  let pad := packet (stack J (fun j => (anchor (t j) : S.X S.F.unit)))
  refine ⟨_, powPt (stack I x) (n * Fintype.card I) ⊗ᵍ S.X.o D, y,
    packet (S.X.o D), pad + packet (S.X.o (powReg A (n * Fintype.card I))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [H.price_packet, H.zero]
  · rw [map_add, H.price_packet (S.X.o _), H.zero, add_zero]; exact H.ticks ..
  · rw [packet_ten, packet_powPt, mul_smul]
  · rw [ey, add_left_comm]
  · rwa [Nat.cast_mul, Real.sqrt_mul (by positivity), mul_assoc] at d

include H in
theorem average (I : Slots) (x : I → S.X A) :
    h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, h (x i) := by
  have e := (H.tracks_stack I x).eq
  simp only [map_nsmul, map_sum, H.price_packet, ← WT.cast_nat_mul] at e
  rw [← e, WT.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end OAI.NumberTheory.HeckeWeil.G.Proto
