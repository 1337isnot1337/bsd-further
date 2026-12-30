/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Mono

/-!
# Monomial coefficients and Taylor jets at zero

Unitriangularity over any smooth local base.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open PowerSeries

variable (E : Curve) (A : Type) [CommRing A] [IsLocalRing A] [E.Smooth A] {n : ℕ}

theorem van_mono (p : Pole n) : E.Van 0 (n - p.val) (E.mono A p) := by
  rw [Van, mono, map_mul, map_pow, taylor_zero_sz]
  exact dvd_mul_left ..

theorem jet_mono (p : Pole n) : E.jet 0 (n - p.val) (E.mono A p) = 1 := by
  rw [jet_def, mono, map_mul, map_pow, taylor_zero_sz, mul_comm]
  conv_lhs => arg 1; rw [← zero_add (n-p.val)]
  rw [coeff_X_pow_mul]
  simp

variable {E A}

theorem jet_eq_mono_coeff
    (p : Pole n)
    {s : (E.X A).Fn} (hv : E.Van 0 (n - p.val) s)
    {c : Pole n → A} (h : ∑ q, c q • E.mono A q = s)
    : E.jet 0 (n - p.val) s = c p := by
  subst s
  -- Read coefficients in order of increasing vanishing order. Earlier
  -- coefficients vanish by induction and later monomials have zero jet here.
  induction p using (measure fun q : Pole n => n - q.val).wf.induction with
  | h p ih =>
    rw [map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · rw [map_smul, jet_mono, smul_eq_mul, mul_one]
    intro q _ hqp
    have ne : n - q.val ≠ n - p.val := by
      have := p.le
      have := q.le
      exact fun h => hqp (Pole.ext (by omega))
    rcases lt_or_gt_of_ne ne with hq | hq
    · have z : c q = 0 := (ih q hq (hv.mono hq.le)).symm.trans (hv.jet_zero hq)
      rw [z, zero_smul, map_zero]
    · rw [map_smul, (E.van_mono A q).jet_zero hq, smul_zero]

end OAI.NumberTheory.BSD.RADCOM.Curve
