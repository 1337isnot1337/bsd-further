/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Spool

/-!
# Representatives over fields of definition
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto FieldChart
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {p : Primes} {w : V p} {K : Subfield ℂ} {N : ℕ}

theorem OverField.exists_rep (h : OverField K w) (hN : 3 ≤ N) (hw : At N w) {k : ℕ}
    (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x ∧ x ∈ based K ∧ Light x ∧
      shine x = 1 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨_, s⟩ := shield_for hN hw hk
  obtain ⟨x, B, b⟩ := s.bottom
  refine ⟨x, b.rep, b.horiz, based_of_fixed (fun σ hσ => ?_), b.light, b.clean⟩
  have d := b.diag σ
  rw [furl_eq, cxCV_diag, h σ hσ] at d
  exact d.unique hN b

lemma OverField.rep_prime (h : OverField K w)
    (hN : 3 ≤ N) (hw : At N w) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1 := by
  simpa only [pow_one] using h.exists_rep (k := 1) hN hw (by rwa [pow_one])

lemma OverField.rep_fiber (h : OverField K w)
    (hN : 3 ≤ N) (hK : HasRoots K N)
    (hw : At N w) {k : ℕ} (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (fiber N K) (p.val ^ k) x := by
  obtain ⟨x, hx, hx', hk', -⟩ := h.exists_rep hN hw hk
  exact ⟨x, hx, hx'.to_fiber hN hK hk'⟩

theorem exists_glowRoot [NeZero N] {n : ℕ} (hn : n ≠ 0) {x : X} (hx : Horiz (full N) n x)
    (hl : Light x) : ∃ s F, GlowRoot N n x s F := by
  obtain ⟨F, r⟩ := Rooted.make hn hx hl
  refine ⟨
    _,
    F,
    r.holo,
    r.root,
    r.lace.read hx.mem hl r.root,
    r.lace.expands.has.hasSum r.period r.holo,
    fun γ hγ hu τ => ?_
  ⟩
  rw [← sgQ_smul]
  refine r.parabolic (sg_mem hγ) (z := ↑(0 : ℚ)) ?_ τ
  have e : (sgQ γ).m.b = 0 := by simp [hu]
  have h : (sgQ γ).m.d ≠ 0 := fun hd =>
    ((sgQ γ).m.det.ne_zero) (by rw [GL2.val_det, e, hd, mul_zero, zero_mul, sub_self])
  rw [QG.smul_zero, Auto.ratio_ne_zero _ h, e, zero_div]

theorem exists_light_far_lt_one (hK : HasRoots K 3) :
    ∃ x, Light x ∧ x ∈ fiber 3 K ∧ x ≠ 0 ∧ far x < 1 := by
  have r := (bar_haupt (show Pedestal 3 from Or.inl rfl)).inv
  exact ⟨_, r.light, r.mem hK, r.ne, by simpa only [sgAct_one] using r.zero_lt⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
