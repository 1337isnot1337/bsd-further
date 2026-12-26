/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tally
open NSA Growth

/-- Cone criterion for ascending a binary relation. -/
structure ConeRel {K : Type*} [Field K] [LinearOrder K] (R : K → K → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y u v}, R x y → R u v → R (x + u) (y + v)
  scale : ∀ {a x y}, 0 ≤ a → R x y → R (a * x) (a * y)

variable {K : Type*} [Field K] [LinearOrder K]

@[trop_unfold] def PlusBound (k x y : K) : Prop := x ≼ₐ[k] y ∧ 0 ≤ y
scoped notation:50 x:51 " ≼₊ " y:51 => PlusBound 2 x y
scoped notation:50 x:51 " ≼₊[" k "] " y:51 => PlusBound k x y

@[trop_unfold] def TotLittle (k x y : K) : Prop := (x = 0 ∨ x ≺ₐ[k] y) ∧ 0 ≤ y

variable [IsStrictOrderedRing K]

theorem PlusBound.cone (k : K) : ConeRel (PlusBound k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

theorem TotLittle.cone (k : K) : ConeRel (TotLittle k) where
  zero := by trop
  add _ _ := by trop
  scale _ _ := by trop

open HMeasure

variable {I : Obj} {s : HFinset I}

/-- If the sum of `f` is nonzero, compare it with the sum of `g` at one
support point. We only need a maximum for ratios with positive denominator.
The cutoff keeps the denominator positive even at common zeros. -/
private theorem comparison_point (S : (I → K) → K) [Summator S]
    [t : Attains S false (fun p => ∀ i ∈ s, p i)]
    {f g : I → K} (lf : Summator.Valid S f) (lg : Summator.Valid S g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0)
    (peak : (∃ i, i ∈ s) → ∀ δ : K,
      let d i := max (g i) (δ - |f i|)
      (∀ i ∈ s, 0 < d i) → ∃ i ∈ s, ∀ j ∈ s, |f j| / d j ≤ |f i| / d i) :
    0 ≤ S g ∧ (S f = 0 ∨ ∃ i ∈ s, |S f| / 2 ≤ |f i| / g i * S g) := by
  have nonneg : 0 ≤ S g := by
    focus_sum +ae [S]
    exact hg
  refine ⟨nonneg, ?_⟩
  by_cases zero : S f = 0
  · exact .inl zero
  rcases t.bound (p := fun i => i ∈ s) (fun _ hi => hi) lf with h | ⟨m, x, hx, _⟩
  · exact (zero h.2).elim
  -- The constant error δ contributes exactly half the absolute sum.
  let δ := |S f| / 2 / Summator.mass S
  have pos := half_pos (abs_pos.mpr zero)
  let d i := max (g i) (δ - |f i|)
  have hd : ∀ i ∈ s, 0 < d i := by
    intro i hi
    rcases (hg i hi).eq_or_lt with h | h
    · apply lt_of_lt_of_le _ (le_max_right ..)
      rw [hz i hi h.symm, abs_zero, sub_zero]
      exact div_pos pos m
    · exact lt_of_lt_of_le h (le_max_left ..)
  obtain ⟨i, hi, largest⟩ := peak ⟨x, hx⟩ δ hd
  let C := |f i| / d i
  have hc : 0 ≤ C := div_nonneg (abs_nonneg _) (hd i hi).le
  have bound (j) (hj : j ∈ s) : |f j| ≤ C * g j + δ := by
    rcases le_total |f j| δ with small | large
    · exact small.trans (le_add_of_nonneg_left (mul_nonneg hc (hg j hj)))
    have eq : d j = g j := max_eq_left ((sub_nonpos.mpr large).trans (hg j hj))
    have h : |f j| ≤ C * d j := (div_le_iff₀ (hd j hj)).mp (largest j hj)
    rw [eq] at h
    exact h.trans (le_add_of_nonneg_right (div_pos pos m).le)
  -- Sum both signs of f against the same upper bound.
  have total : |S f| ≤ C * S g + Summator.mass S * δ := by
    apply abs_le'.mpr
    constructor
    · focus_sum +ae [S]
      intro j hj
      simpa only [one_mul] using (le_abs_self _).trans (bound j hj)
    · focus_sum +ae [S]
      intro j hj
      simpa only [one_mul] using (neg_le_abs _).trans (bound j hj)
  rw [show Summator.mass S * δ = |S f| / 2 from mul_div_cancel₀ _ m.ne',
    ← sub_le_iff_le_add, sub_half] at total
  refine .inr ⟨i, hi, total.trans (mul_le_mul_of_nonneg_right ?_ nonneg)⟩
  rcases (hg i hi).eq_or_lt with h | h
  · simp only [C, hz i hi h.symm, abs_zero, zero_div, le_refl]
  · exact div_le_div_of_nonneg_left (abs_nonneg _) h (le_max_left ..)

variable {μ : HMeasure I} [SlimSupport μ] [h : Support μ s]

include h in
private theorem heval_support_max {u : I → ℝˢ} (lu : Legal u) (ne : ∃ i, i ∈ s) :
    ∃ i ∈ s, ∀ j ∈ s, u j ≤ u i := by
  rw [← h.eq] at ne ⊢
  obtain ⟨a, ha⟩ := lu.on_supp μ
  have peak : ∃ i ∈ supp μ, ∀ j ∈ supp μ, a j ≤ a i := by
    standardize with ne
    exact Finset.exists_max_image _ a ne
  obtain ⟨i, hi, best⟩ := peak
  refine ⟨i, hi, fun j hj => ?_⟩
  rw [← ha j hj, ← ha i hi]
  exact best j hj

instance hevalPlusBound (k) : Ascend (heval μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    change Legal f at lf
    change Legal g at lg
    obtain ⟨nonneg, zero | ⟨i, hi, ratio⟩⟩ :=
      comparison_point (s := s) (heval μ) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2) (fun i hi e => by trop only [ok i hi, e])
        (fun ne δ _ => heval_support_max (μ := μ)
          (u := fun i => |f i| / max (g i) (δ - |f i|)) (by legal) ne)
    · trop only [zero, nonneg]
    · trop only [ratio, nonneg, ok i hi]

variable {G : Scale} [G.ModMass μ]

/-- On the support the denominator is positive, so taking its reciprocal
is legal in the residue field. -/
private theorem residue_comparison_point {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0) :
    0 ≤ reval μ g ∧ (reval μ f = 0 ∨
      ∃ i ∈ s, |reval μ f| / 2 ≤ |f i| / g i * reval μ g) := by
  apply comparison_point (s := s) (reval μ) (f := f) (g := g) lf lg hg hz
  rintro ⟨x, hx⟩ δ
  dsimp only
  intro pos
  rw [← h.eq] at hx pos ⊢
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Nonempty (SupportObj μ) := ⟨isub x (HFinset.mem_pred.mpr hx)⟩
  let d i := max (g i) (δ - |f i|)
  have nz (i : SupportObj μ) : d (ival i) ≠ 0 :=
    (pos _ (HFinset.mem_pred.mp (ival_mem i))).ne'
  obtain ⟨i, best⟩ := Legal.exists_max
    (f := fun i : SupportObj μ => |f (ival i)| * Scale.invNZ (d (ival i)) (nz i))
    (by
      unfold d
      legal)
  refine ⟨ival i, HFinset.mem_pred.mp (ival_mem i), fun j hj => ?_⟩
  simpa only [Scale.invNZ, d, ival_isub, div_eq_mul_inv] using
    best (isub j (HFinset.mem_pred.mpr hj))

instance revalPlusBound (k) : Ascend (reval (G := G) μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, ratio⟩⟩ :=
      residue_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2) (fun i hi e => by trop only [ok i hi, e])
    · trop only [zero, nonneg]
    · trop only [ratio, nonneg, ok i hi]

instance revalTotLittle (k) : Ascend (reval (G := G) μ) (TotLittle k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, ratio⟩⟩ :=
      residue_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2) (fun i hi e => by trop only [ok i hi, e])
    · trop only [zero, nonneg]
    · trop only [ratio, nonneg, ok i hi]

end OAI.NumberTheory.RankCircuits.Tally
