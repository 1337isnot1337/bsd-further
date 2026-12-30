/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open UpperHalfPlane
local notation "ω" => tatePeriod

open Poch

private def slopes : LambertData where
  R q := deriv (H q)
  S q := deriv (R q)
  analytic_R hu := (H_joint hu.1 (P_ne hu.1 hu.2)).deriv
  analytic_S hu := (R_joint hu.1 (P_ne hu.1 hu.2)).deriv
  recur_R hu := deriv_H_rec hu.1 (P_ne hu.1 hu.2)
  recur_S hu := deriv_R_rec hu.1 (P_ne hu.1 hu.2)

theorem analyticAt_weierX {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t) :=
  (X_joint ht).ana.div_const

theorem analyticAt_weierY {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t) :=
  (Y_joint ht).ana.div_const

private lemma ex_reflected {τ : ℍ} {t v : ℂ} (e : ex t * v = ex τ) :
    v = ex (τ - t) := by
  rw [ex_sub, eq_div_iff (ex_ne _), mul_comm, e]

/-- Off the lattice, the first exponential lies in the Lambert domain and the
normalized coordinates are given by the two Lambert formulas. -/
theorem exists_lambertData_of_off :
    ∃ L : LambertData, ∀ (τ : ℍ) (t q u v : ℂ),
      ex τ = q → ex t = u → u * v = q → t ∉ lat τ →
        LambertDomain q u ∧ weierX τ t = L.X q u v ∧ weierY τ t = L.Y q u v := by
  refine ⟨slopes, ?_⟩
  intro τ t q u v hq hu e h
  subst hq
  subst hu
  rw [ex_reflected e]
  refine ⟨⟨ex_lt τ, ex_mul_pow_ne_one h⟩, ?_, ?_⟩
  · rw [weierX, X_formula h, eta_diag, div_eq_iff (pow_ne_zero _ tatePeriod_ne_zero)]
    simp only [R, LambertData.X, slopes]
    ring
  · rw [weierY, Y_formula h, mul_div_cancel_left₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]
    rfl

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
