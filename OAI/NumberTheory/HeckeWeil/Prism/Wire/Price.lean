/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Packets
public import OAI.NumberTheory.HeckeWeil.Prism.Root.Scalar

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor

variable {R : Type}
variable (v : Studio R)

open Bell MvPolynomial MeasureTheory Insertion

/-- Tap endpoint. -/
def pair (x : Plane) (i : Bool) : Pair Site := ⟨posn x i, 0⟩

/-- Envelope of taps. -/
def chart (x : Plane) := (pair x false).pl ⊔ (pair x true).pl

/-- Root at hub. -/
def base (J t : ℝ) : Pair Site := ⟨hub J, -t⟩

/-- Tape price formula. -/
def amount (x : Plane) (J t : ℝ) := Nat.card R * excess (chart x) (base J t).pl

/-- Root intercept high enough. -/
def ready (t : ℝ) := 0 < -t

variable (x : Plane)

variable [Fintype R]

/-- All variable taps. -/
@[reducible] def rack : Feat (MvPolynomial R ℚ) :=
  Feature.prod fun i => Feature.prod fun z => tapFeat (X z) (pair x i)

lemma rack_coeff (n : Notes R) (d : R → ℕ) :
    ((rack (R := R) x).val n).coeff (Finsupp.equivFunOnFinite.symm d) =
      if row n = d then 1 else 0 := by
  classical
  have e : (rack x).val n =
      monomial (Finsupp.equivFunOnFinite.symm (row n)) 1 := by
    change ∏ i, ∏ z : R, (X z : MvPolynomial R ℚ) ^ n i z = _
    rw [Finset.prod_comm, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [row, pow_add]
  rw [e, coeff_monomial]
  simp

variable [SaleAPI] (P : Price Site (Tariff.cold ℚ))

lemma rack_bell : bell P (rack (R := R) x) = ∏ z : R, pipe P (pair x) (fun _ => X z) := by
  simp_rw [rack, bell_prod]
  rw [Finset.prod_comm]
  rfl

lemma tape_bell (J t : ℝ) :
    bell P (tape (R := R) x J t) =
    via (roots ℚ ℚ (fun _ : R => base J t)) (bell P (rack x)) := by
  rw [via_bell]
  refine eq_match id (fun n : Notes R => (row n, n)) ⟨?_, fun n _ => ⟨n, rfl⟩, ?_, ?_, ?_⟩
  · intro a n m
    change ((a = hub J → row n = row m) ∧ (∀ i, a = posn x i → n i = m i)) ↔
      ((∀ z, a = hub J → row n z = row m z) ∧ (∀ i z, a = posn x i → n i z = m i z))
    simp only [funext_iff]
    exact and_congr forall_comm (forall_congr' fun _ => forall_comm)
  · rintro ⟨(d : R → ℕ), (n : Notes R)⟩ h
    change ((rack x).val n).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 at h
    rw [rack_coeff] at h
    split at h
    · subst d; exact ⟨n, rfl⟩
    · contradiction
  · intro n
    change (1 : ℚ) = ((rack x).val n).coeff (Finsupp.equivFunOnFinite.symm (row n))
    rw [rack_coeff, ite_eq_left rfl]
  · intro n _
    change load n * t = ∑ z, row n z * (- -t) + ∑ i, ∑ z, n i z * (0 : ℝ)
    rw [← deg_row]
    simp [deg, Finset.sum_mul]

lemma tape_price [WidthRules] [Price.ScoreRules] (J : ℝ) {t : ℝ} (ht : ready t) :
    sale P (tape (R := R) x J t) = (amount (R := R) x J t : ℝ) := by
  let a : Option Bool → Pair Site := fun i => i.elim (base J t) (pair x)
  have htop : TopTap a (base J t) :=
    ⟨⟨none, rfl⟩, fun | none => .refl _ | some _ => .inr ht⟩
  have henv : env a = (base J t).pl ⊔ chart x := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ ?_
      rintro (_ | (_ | _)) _
      · exact le_sup_left
      · exact le_sup_left.trans le_sup_right
      · exact le_sup_right.trans le_sup_right
    · exact sup_le (le_env a none) (sup_le (le_env a (some false)) (le_env a (some true)))
  have hscalar : cost P (fun _ : Unit => base J t) a (fun _ _ => 1) =
      (↑(excess (chart x) (base J t).pl) : EReal) := by
    change scalar P (base J t) a = _
    rw [scalar_eq P htop, henv]
    congr 1; unfold excess
    refine integral_congr_ae (.of_forall fun p => ?_)
    change max ((base J t).pl p) (chart x p) - (base J t).pl p =
      max (chart x p - (base J t).pl p) 0
    rw [← max_sub_sub_right, sub_self, max_comm]
  have hone : Prism.bill (fun _ : Unit => base J t)
        (pipe P (pair x) (fun _ => (X () : MvPolynomial Unit ℚ))) =
      cash (excess (chart x) (base J t).pl) := by
    rw [← bill_tap (fun _ : Unit => base J t) ()]
    have hpipe : pipe P (pair x) (fun _ => (X () : MvPolynomial Unit ℚ)) *
        tap P (X ()) (base J t) = model P ℚ a (fun _ _ => 1) := by
      simp only [model, lin_unit, pipe, Fintype.prod_option, a, Option.elim, mul_comm]
    rw [hpipe]
    exact model_cash (fun _ : Unit => base J t) a (fun _ _ => 1) hscalar
  rw [← price_bell, tape_bell, rack_bell, ← Prism.bill]
  have hdiag : (∏ z : R, pipe P (pair x) (fun _ => (X z : MvPolynomial R ℚ))) =
      ∏ z : R, (pipe P (pair x) (fun _ => (X () : MvPolynomial Unit ℚ))).send (plant ℚ ℚ z) :=
    Finset.prod_congr rfl fun z _ => by simp [pipe_send]
  rw [hdiag, bill_diagonal]
  simp_rw [hone]
  rw [← cash_sum, price_cash]
  simp [amount, Nat.card_eq_fintype_card]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
