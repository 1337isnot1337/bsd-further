/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Pencil
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos

/-!
# Polarization on Gaussian channels

From a `Ticket` deduce a trace-Frobenius inequality on every finite
family of channels, the key step in bounding Gram rank.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

variable {I : Type}
variable {p : Channel I → ℝ} {q : ThetaWord I → ℝ} {β : ℝ}

private theorem gi_twice (u : Channel I) : gi • (gi • u) = -u := by
  rw [smul_smul, show gi * gi = -1 by decide, neg_one_smul]

private theorem polar_gi (hi : ∀ u, p (gi • u) = p u) (u v)
    : polar p (gi • u) (gi • v) = polar p u v := by
  simp only [polar, ← smul_add, hi]

private theorem polar_gi_left (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (u v)
    : polar p (gi • u) v = - polar p u (gi • v) := by
  rw [← polar_gi hi, gi_twice, hp.polar_neg_left]

namespace Ticket

private theorem twist_both (h : Ticket p β q) (u v L)
    : polar q (mixed (gi • u) (gi • v)) L = polar q (mixed u v) L := by
  let F := AddMonoidHom.mk' (fun z => polar q (mixed u z) L) (fun a b => h.add_right u a b L)
  rw [h.twist, gi_twice]
  exact neg_eq_iff_eq_neg.mpr (map_neg F v)

/-- Polarize a diagonal identity for two families that are additive when paired
with any word. We use this first in the left channel and then in the right. -/
private theorem polar_cross (X Y : Channel I → ThetaWord I)
    (hx : ∀ a b L, polar q (X (a + b)) L = polar q (X a) L + polar q (X b) L)
    (hy : ∀ a b L, polar q (Y (a + b)) L = polar q (Y a) L + polar q (Y b) L)
    {c : ℝ} (diag : ∀ a, polar q (X a) (Y a) = c * p a) (a b) :
    polar q (X a) (Y b) + polar q (Y a) (X b) = 2 * c * polar p a b := by
  have hy' (L) : polar q L (Y (a + b)) = polar q L (Y a) + polar q L (Y b) := by
    rw [polar_comm, hy, polar_comm _ (Y a), polar_comm _ (Y b)]
  have he := diag (a + b)
  rw [hx, hy', hy', diag, diag, polar_comm _ (X b) (Y a),
    ← plus_two_polar p, smul_eq_mul] at he
  linarith only [he]

private theorem polar_first (h : Ticket p β q) (u w v)
    : polar q (mixed u v) (mixed w v) = polar p u w * p v := by
  have add := fun a b => h.add_left a b v
  have diag (a) : polar q (mixed a v) (mixed a v) = p v * p a := by
    rw [h.para.polar_self, h.norm_mixed, mul_comm]
  have he := polar_cross (p := p) (fun a => mixed a v) (fun a => mixed a v) add add diag u w
  linarith only [he]

theorem polar_four (h : Ticket p β q) (u w v z)
    : polar q (mixed u v) (mixed w z) + polar q (mixed w v) (mixed u z)
      = 2 * polar p u w * polar p v z :=
  polar_cross (mixed u) (mixed w) (h.add_right u) (h.add_right w) (h.polar_first u w) v z

theorem polar_twisted (h : Ticket p β q) (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (u w v z)
    : polar q (mixed u v) (mixed w z) + polar q (mixed (gi • u) v) (mixed (gi • w) z)
      = 2 * (polar p u w * polar p v z + polar p u (gi • w) * polar p v (gi • z)) := by
  rw [h.twist]
  have he := h.polar_four u (gi • w) (gi • v) z
  rw [h.twist_both, polar_gi_left hp hi] at he
  linarith [h.polar_four u w v z]

end Ticket

variable {J : Type} [Fintype J]

/--
Squared Frobenius norm of the skew cross block is at most that
of the diagonal block. Apply cone self-duality to polar matrices
on two concatenated channel families.
-/
private theorem sum_twist_le
    (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (hp0 : ∀ u, 0 ≤ p u) (u : J → Channel I)
    : (∑ i, ∑ j, polar p (u i) (gi • u j) ^ 2) ≤ ∑ i, ∑ j, polar p (u i) (u j) ^ 2 := by
  have h :=
    Energy.SymMat.dot_nonneg (hp.polarMat_nonneg hp0 (Sum.elim u (fun i => gi • u i)))
      (hp.polarMat_nonneg hp0 (Sum.elim u (fun i => -(gi • u i))))
  simp only [Energy.SymMat.dot_entries, polarMat_mat, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, hp.polar_neg_left, hp.polar_neg_right, polar_gi hi, neg_neg]
    at h
  simp only [polar_gi_left hp hi, neg_mul, mul_neg, neg_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    at h
  simp only [sq]
  linarith

theorem Ticket.trace_sq
    (h : Ticket p β q) (hp : Para p) (hi : ∀ u, p (gi • u) = p u) (hp0 : ∀ u, 0 ≤ p u) (hβ : 0 ≤ β)
    (u : J → Channel I)
    : β * (∑ i, p (u i)) ^ 2 ≤ 4 * ∑ i, ∑ j, polar p (u i) (u j) ^ 2 := by
  have h₁ := h.lower (∑ i, mixed (u i) (u i))
  simp only [map_sum, b_mixed hp, hp.polar_self, h.para.sum] at h₁
  have h₂ := le_trans (mul_nonneg hβ (sq_nonneg _)) (h.lower (∑ i, mixed (gi • u i) (u i)))
  rw [h.para.sum] at h₂
  refine (le_add_of_le_of_nonneg h₁ h₂).trans ?_
  simp only [← Finset.sum_add_distrib, h.polar_twisted hp hi]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← sq]
  linarith [sum_twist_le hp hi hp0 u]

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
