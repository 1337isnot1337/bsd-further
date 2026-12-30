module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Scene

/-! A finite rational comparison box following all words in a menu.
Every nonempty word pays 100h per letter. At the maximum word length
we can replace the whole remaining tree by a complete basis. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall QBox Real Filter

variable {A I : Type} [Fintype A] [Fintype I] (g : I → (A → ℚ) ≃ₗ[ℚ] (A → ℚ))

def mass (h : ℝ) (x : QBox A A) := ∑ c, exp (x.s c / h)

private def step (δ : ℝ) (y : QBox A A) : QBox A A where
  C := I × y.C
  s p := y.s p.2 - δ
  col p := (y.mix (g p.1)).col p.2

private lemma tree {h M : ℝ} (hh : 0 < h)
    (hu : mass h ((units A A).shift (-M)) ≤ 1e-14)
    (hg : Fintype.card I ≤ 64) (n : ℕ) (hn : n * (100 * h) ≤ M) :
    ∃ v : QBox A A, v.Spreads (-M) ∧ v.Dull ∧ mass h v ≤ 1e-13 ∧
      let x := (outer A).concat v
      ∀ i c, -(n * (100 * h)) < x.s c →
        ∃ d, v.col d = (x.mix (g i)).col c ∧ v.s d = x.s c - 100 * h := by
  let base := (units A A).shift (-M)
  have bd : base.Dull := fun _ => show 0 + -M ≤ 0 by
    have := (show 0 ≤ (n : ℝ) * (100 * h) by positivity).trans hn
    linarith
  have sp : base.Spreads (-M) := spreads_shift_units _ _ _
  induction n with
  | zero =>
    refine ⟨base, sp, bd, hu.trans (by norm_num), fun i c hc => ?_⟩
    have e : ((outer A).concat base).Dull := Dull.concat (fun _ => le_rfl) bd
    exact False.elim (not_le.mpr hc (by simpa using e c))
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨v, p, d, m, e⟩ := ih (by linarith)
    let x := (outer A).concat v
    have dx : x.Dull := Dull.concat (fun _ => le_rfl) d
    let y := base.concat (step g (100 * h) x)
    refine ⟨y, sp.mono (le_concat_left ..), Dull.concat bd ?_, ?_, ?_⟩
    · exact fun c => sub_nonpos.mpr ((dx c.2).trans (by positivity))
    · have eq : mass h y = mass h base + Fintype.card I * (mass h v + 1) * exp (-100) := by
        have r (c) : exp ((x.s c - 100 * h) / h) = exp (x.s c / h) * exp (-100) := by
          rw [sub_div, mul_div_cancel_right₀ _ hh.ne', sub_eq_add_neg, exp_add]
        have mx : mass h x = mass h v + 1 := by
          simp [mass, x, concat, outer, add_comm]
        change (∑ c : base.C ⊕ I × x.C, exp (y.s c / h)) = _
        rw [Fintype.sum_sum_type]
        congr 1
        rw [← mx, Fintype.sum_prod_type]
        change (∑ _ : I, ∑ c, exp ((x.s c - 100 * h) / h)) = _
        simp_rw [r, ← Finset.sum_mul]
        simp [mass, mul_assoc]
      have a : exp (-100) ≤ 1e-20 := by
        have b : (2 : ℝ) ^ 100 ≤ exp 100 := by
          rw [show (100 : ℝ) = ↑(100 : ℕ) * 1 by norm_num, exp_nat_mul]
          gcongr; linarith [add_one_le_exp 1]
        rw [exp_neg, ← one_div]
        exact le_trans (one_div_le_one_div_of_le (by norm_num) b) (by norm_num)
      rw [eq]
      have : (Fintype.card I : ℝ) ≤ 64 := by exact_mod_cast hg
      exact (add_le_add hu (mul_le_mul (mul_le_mul this
        (add_le_add_left m _) (by unfold mass; positivity) (by norm_num)) a
        (by positivity) (by norm_num))).trans (by norm_num)
    · intro z i c hc
      suffices ∃ d, x.col d = z.col c ∧ x.s d = z.s c by
        obtain ⟨d, hd, hs⟩ := this
        refine ⟨.inr (i, d), ?_, congrArg (· - 100 * h) hs⟩
        change (x.mix (g i)).col d = _
        simp [QBox.mix, hd]
      rcases c with u|c
      · exact ⟨.inl u, rfl, rfl⟩
      rcases c with u|⟨j, c⟩
      · change _ < 0 + -M at hc
        rw [Nat.cast_succ] at hc
        linarith
      change _ < x.s c - 100 * h at hc
      rw [Nat.cast_succ] at hc
      obtain ⟨d, hd, hs⟩ := e j c (by change _ < x.s c; linarith)
      exact ⟨.inr d, hd, hs⟩

theorem build {h : ℝ} (hh : 0 < h) (hg : Fintype.card I ≤ 64) :
    ∃ v : QBox A A, mass h v ≤ 1e-13 ∧
      let x := (outer A).concat v
      (∃ m, x.Range m) ∧ ∀ i, (x.mix (g i)).shift (-(100 * h)) ≤ x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((Fintype.card A : ℝ) ^ 2 * 1e14)
  let M := (n : ℝ) * (100 * h)
  have hu : mass h ((units A A).shift (-M)) ≤ 1e-14 := by
    have e : -M / h = -(n * 100) := by unfold M; field_simp
    simp [mass, units, QBox.shift, e, exp_neg]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [add_one_le_exp (n * 100)]
  obtain ⟨v, p, d, m, e⟩ := tree g hh hu hg n le_rfl
  let x := (outer A).concat v
  have sp : x.Spreads (-M) := p.mono (le_concat_right ..)
  refine ⟨v, m, ⟨-M, Dull.concat (fun _ => le_rfl) d, sp⟩, fun i => le_of_columns fun c => ?_⟩
  rcases le_or_gt (x.s c) (-M) with a|a
  · exact (sp _).down (show x.s c + -(100 * h) ≤ -M by linarith)
  obtain ⟨j, hj, sj⟩ := e i c a
  change x.Has ((x.mix (g i)).col c) (x.s c + -(100 * h))
  rw [← hj, ← sub_eq_add_neg, ← sj]
  exact (v.column j).mono (le_concat_right ..)
end OAI.NumberTheory.BSD.RADCOM.WordPanel
