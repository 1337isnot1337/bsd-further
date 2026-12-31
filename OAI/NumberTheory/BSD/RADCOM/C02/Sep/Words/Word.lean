/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Scene

/-! A finite rational comparison box following all words in a menu.
Every nonempty word pays 100h per letter. Among boxes that absorb
all discounted gates, take one with nearly minimal tail mass.
Applying the gates once more gives another such box. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall QBox Real Filter

variable {A I : Type} [Fintype A] [Fintype I] (g : I → (A → ℚ) ≃ₗ[ℚ] (A → ℚ))

def mass (h : ℝ) (x : QBox A A) := ∑ c, exp (x.s c / h)

section
omit [Fintype A]

private def step (δ : ℝ) (x : QBox A A) : QBox A A where
  C := I × x.C
  s p := x.s p.2 + -δ
  col p := (x.mix (g p.1)).col p.2

private lemma gate_le_step (δ : ℝ) (x : QBox A A) (i : I) :
    (x.mix (g i)).shift (-δ) ≤ step g δ x :=
  le_of_columns fun c => (step g δ x).column (i, c)

private lemma step_mono (δ : ℝ) {x y : QBox A A} (h : x ≤ y) :
    step g δ x ≤ step g δ y := by
  apply le_of_columns
  rintro ⟨i, c⟩
  exact (((column_le h c).mix (g i)).shift (-δ)).mono (gate_le_step g δ y i)

private lemma mass_step {h : ℝ} (hh : 0 < h) (hg : Fintype.card I ≤ 65)
    (v : QBox A A) :
    mass h (step g (100 * h) ((outer A).concat v)) ≤ 1e-15 * (1 + mass h v) := by
  let x := (outer A).concat v
  have discount : (Fintype.card I : ℝ) * exp (-100) ≤ 1e-15 := by
    have b : (2 : ℝ) ^ 100 ≤ exp 100 := by
      rw [show (100 : ℝ) = ↑(100 : ℕ) * 1 by norm_num, exp_nat_mul]
      gcongr
      linarith [add_one_le_exp 1]
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have card : (Fintype.card I : ℝ) ≤ 65 := by exact_mod_cast hg
    linarith
  have scale (c : x.C) :
      exp ((x.s c + -(100 * h)) / h) = exp (-100) * exp (x.s c / h) := by
    rw [add_div, neg_div, mul_div_cancel_right₀ _ hh.ne', exp_add, mul_comm]
  change (∑ p : I × x.C, exp ((x.s p.2 + -(100 * h)) / h)) ≤ _
  rw [Fintype.sum_prod_type]
  simp_rw [scale]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have mx : mass h x = 1 + mass h v := by simp [mass, x, concat, outer]
  rw [← mul_assoc, ← mx]
  have nonneg : 0 ≤ mass h x := by
    unfold mass
    positivity
  exact mul_le_mul_of_nonneg_right discount nonneg

end

theorem build {h : ℝ} (hh : 0 < h) (hg : Fintype.card I ≤ 64) :
    ∃ v : QBox A A, mass h v ≤ 1e-13 ∧
      let x := (outer A).concat v
      (∃ m, x.Range m) ∧ ∀ i, (x.mix (g i)).shift (-(100 * h)) ≤ x := by
  -- The identity preserves a spanning family even for an empty menu.
  let gates : Option I → (A → ℚ) ≃ₗ[ℚ] (A → ℚ) := fun i => i.elim (.refl ..) g
  let images (v : QBox A A) := step gates (100 * h) ((outer A).concat v)
  let stable (v : QBox A A) := (∃ m, v.Range m) ∧ images v ≤ v
  have images_dull {v : QBox A A} (hv : v.Dull) : (images v).Dull := by
    have dx : ((outer A).concat v).Dull := Dull.concat (fun _ => le_rfl) hv
    exact fun c => add_nonpos (dx c.2) (neg_nonpos.mpr (by positivity))
  have start : stable (units A A) := by
    have dull : (units A A).Dull := fun _ => le_rfl
    exact ⟨⟨0, dull, spreads_units A A⟩, (images_dull dull).units⟩
  -- Monotonicity gives images (images v) ≤ images v whenever images v ≤ v.
  have advance (v : QBox A A) (hv : stable v) : stable (images v) := by
    obtain ⟨⟨m, r⟩, le⟩ := hv
    have sp := r.spreads.mono (le_concat_right (outer A) v)
    refine ⟨⟨m + -(100 * h), images_dull r.dull, ?_⟩, ?_⟩
    · exact (sp.shift _).mono (gate_le_step gates (100 * h) ((outer A).concat v) none)
    · apply step_mono gates (100 * h)
      exact concat_le (le_concat_left ..) (le.trans (le_concat_right ..))
  -- Compare a near minimizer with its own discounted images.
  let S : Set ℝ := {t | ∃ v, stable v ∧ mass h v = t}
  have ne : S.Nonempty := ⟨_, units A A, start, rfl⟩
  have lower : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    unfold mass
    positivity
  obtain ⟨_, ⟨v, hv, rfl⟩, near⟩ := Real.lt_sInf_add_pos ne (by norm_num : (0 : ℝ) < 1e-14)
  have bound : sInf S ≤ mass h (images v) := csInf_le lower ⟨images v, advance v hv, rfl⟩
  have card : Fintype.card (Option I) ≤ 65 := by
    rw [Fintype.card_option]
    omega
  have small := mass_step gates hh card v
  obtain ⟨⟨m, r⟩, le⟩ := hv
  refine ⟨v, ?_, ⟨m, Dull.concat (fun _ => le_rfl) r.dull, r.spreads.mono (le_concat_right ..)⟩,
    fun i => ?_⟩
  · linarith only [near, bound.trans small]
  exact (gate_le_step gates (100 * h) ((outer A).concat v) (some i)).trans
    (le.trans (le_concat_right ..))

end OAI.NumberTheory.BSD.RADCOM.WordPanel
