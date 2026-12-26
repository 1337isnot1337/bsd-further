/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Profile

/-!
# Beacon seeds: glow of digit shifts

Profiles of grid-uniform readings plus digit shifts satisfy call bounds
on the doubled grid, via bin discrepancy, Gaussianity and fine rounding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

open OAI.NumberTheory.HeckeWeil.Information OAI.NumberTheory.ShaFiniteness Sheet Real

variable {W : Coh} [W.Metric] {G : Type} [AddCommGroup G] {D : ℕ}
  {σ : Type} {p : Polar W G D σ} {q : Param}
  {K : W.Book} {α α' : Type}

namespace Seed
open scoped BigOperators

variable (s : Seed p q) {U : Type} [AddCommGroup U] {n : ℕ}
  (l : Grid G n U) (hn : n ∣ D) (hH : H q ∣ n)

include hn hH in
private lemma usable_of_shift (f : α → G)
    (h : ∀ u, ∃ e : Equiv.Perm α, ∀ a, f (e a) = f a + l.val u) : s.Usable f := by
  intro v
  -- Lift a shift by -i to identify the fiber at i with the zero fiber.
  choose u hu using l.bin_shift (p.c v) hn hH
  choose e he using h
  refine uniform_of_fibers (B := {a // s.label v (f a) = 0}) fun i => ?_
  exact (e (u (-i))).subtypeEquiv fun a => by
    simp only [Function.comp_apply, he, label, hu, ← sub_eq_add_neg, sub_eq_zero]

include hn hH in
lemma usable_translate (g : G) : s.Usable (fun u => l.val u + g) :=
  s.usable_of_shift l hn hH _ fun u =>
    ⟨Equiv.addRight u, fun a => by simp [add_right_comm]⟩

include hn hH in
lemma usable_joint (f : α → G) :
    s.Usable (fun x : α × U => l.val x.2 + f x.1) :=
  s.usable_of_shift l hn hH _ fun u =>
    ⟨Equiv.prodCongr (Equiv.refl α) (Equiv.addRight u), fun a => by
      simp [add_right_comm]⟩

/-- Reading on external-digit and grid-variable product. -/
def wave {d : ℕ} (z : α → Fin d → ℤ) (g : Fin d → G) (x : α × U) : G :=
  l.val x.2 + dot (z x.1) g

variable {d : ℕ} (z : α → Fin d → ℤ)

include hn hH in
lemma usable_wave (g : Fin d → G) : s.Usable (wave l z g) :=
  s.usable_joint l hn hH (fun a => dot (z a) g)

variable [Finite U] [Finite α] [Nonempty α]

private lemma discrepancy (v : σ)
    {b : ℝ} (hb : 1 ≤ b) (hz : ∀ a i, |(z a i : ℝ)| ≤ b)
    (g h : Fin d → G) (hk : ∀ i, (2*n) • (h i - g i) = 0)
    (r : ℝ) (hr : ∀ i, dist ((p.c v).val (g i)) ((p.c v).val (h i)) ≤ r) :
    prob (fun x => s.label v (wave l z g x) ≠ s.label v (wave l z h x)) ≤
      4 * H q * d * b * r := by
  cases nonempty_fintype α
  cases nonempty_fintype U
  rw [prob_eq_expect, expect_prod]
  refine Finset.expect_le Finset.univ_nonempty (fun a _ => ?_)
  have hz' : ∀ i, ‖z a i‖ ≤ b := fun i => by rw [Int.norm_eq_abs]; exact hz a i
  have t := l.bin_dot_le (H := H q) (p.c v) (z a) g h hk (zero_le_one.trans hb) hz' hr
  simp only [Fintype.card_fin, ← mul_assoc] at t
  refine le_trans (Finset.expect_le_expect (fun i _ => ?_)) t
  simp only [ne_eq, label, wave]
  split_ifs <;> exact le_rfl

variable [Coh.Book.Enc.Laws K]

private lemma gauss_scale (e : K.Enc α') {r t : α' → Dig (H q)}
    (hr : Uniform r) (ht : Uniform t) {d b u : ℝ} (hu : 0 ≤ u)
    (hp : prob (fun x => r x ≠ t x) ≤ 4 * H q * d * b * u) :
    (e.scaled q r).d₂ (e.scaled q t) ≤ scale q d b * √√u := by
  rw [e.d₂_scaled]
  apply (mul_le_of_le_one_left (NFlag.d₂_nonneg ..) (inv_le_one_of_one_le₀ (β_one q))).trans
  apply (e.d₂_le hr ht).trans
  rw [scale, card_dig, Nat.cast_pow, mul_assoc _ (√√_) _, ← sqrt_mul' _ (sqrt_nonneg u),
    ← sqrt_mul' _ hu]
  have hl : 0 ≤ log ((H q : ℝ)^2) :=
    log_nonneg (one_le_pow₀ (by exact_mod_cast (NeZero.one_le : 1 ≤ H q)))
  gcongr

variable [BackAPI]

include hn hH in
lemma glow (e : K.Enc (α × U)) (hd : 0 < d)
    {b : ℝ} (hb : 1 ≤ b) (hz : ∀ a i, |(z a i : ℝ)| ≤ b)
    (S : Set (Fin d → G)) (hk : ∀ g ∈ S, ∀ i, (2*n) • g i = 0) :
    p.Glows q e.box b S (fun g => s.profile e (wave l z g)) where
  dpos := hd
  one := hb
  reg := e.register
  good g := s.good_profile _ (s.usable_wave l hn hH z g)
  call v g hg h hh r u hr hu hr' := by
    have hs : 1 ≤ scale q d b := scale_one q (by exact_mod_cast hd) hb
    have spos : 0 < scale q d b := zero_lt_one.trans_le hs
    by_cases hn' : g = h
    · subst h
      rw [NFlag.call_at _ rfl, OAI.NumberTheory.HeckeWeil.AR.call_self, max_eq_right (neg_nonpos.mpr (by positivity)),
        mul_zero]
      positivity
    have uh := s.usable_wave l hn hH z h v
    have ug := s.usable_wave l hn hH z g v
    have bound := gauss_scale e uh ug hr.le (s.discrepancy l z v hb hz h g
      (fun i => by rw [smul_sub, hk g hg, hk h hh, sub_self]) r
      (fun i => by rw [dist_comm]; exact hr' i))
    rw [mul_assoc 16 _ (√√r)]
    refine NFlag.call_rnd (e.scaled_pos q _) (by wt) _ (e.displ_scaled q uh ug)
      (by positivity) ?_ bound ?_ hu
    · rw [coe_toNNReal _ (sq_nonneg _)]
      exact pow_le_pow_left₀ (NFlag.d₂_nonneg ..) bound _
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hn'
      exact (s.fine v hi).trans ((sqrt_le_sqrt (sqrt_le_sqrt (hr' i))).trans
        (le_mul_of_one_le_left (sqrt_nonneg _) hs))

end Seed
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
