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

open HMeasure

variable {I : Obj} {s : HFinset I}
variable {μ : HMeasure I} [SlimSupport μ] [h : Support μ s]

/-- A maximal ratio controls half the absolute integral. Raise the denominator
only where the mass times the absolute integrand is below that threshold.
This makes it positive even at a common zero of `f` and `g`. -/
private theorem comparison_point (S : (I → K) → K) [Summator S]
    [t : Attains S false (fun p => ∀ i ∈ s, p i)]
    {f g : I → K} (lf : Summator.Valid S f) (lg : Summator.Valid S g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0)
    (peak : (∃ i, i ∈ s) → ∀ a : K,
      let d := fun i => max (g i) (a - Summator.mass S * |f i|)
      (∀ i ∈ s, 0 < d i) → ∃ i ∈ s, ∀ j ∈ s, |f j| / d j ≤ |f i| / d i) :
    0 ≤ S g ∧ (S f = 0 ∨ ∃ i ∈ s, |S f| / 2 ≤ |f i| / g i * S g) := by
  have support : ∀ i ∈ s, i ∈ s := fun _ hi => hi
  have nonneg : 0 ≤ S g := by
    rw [← (Sums.zero S).eq]
    exact Attains.le S false (p := fun i => i ∈ s) support (Sums.zero S).valid lg hg
  refine ⟨nonneg, ?_⟩
  by_cases zero : S f = 0
  · exact .inl zero
  obtain ⟨m, j, hj, _⟩ :=
    (t.bound (p := fun i => i ∈ s) support lf).resolve_left fun e => zero e.2
  let a := |S f| / 2
  let d i := max (g i) (a - Summator.mass S * |f i|)
  have pos : ∀ i ∈ s, 0 < d i := by
    intro i hi
    rcases (hg i hi).eq_or_lt with e | p
    · apply lt_max_of_lt_right
      rw [hz i hi e.symm, abs_zero, mul_zero, sub_zero]
      exact half_pos (abs_pos.mpr zero)
    · exact lt_max_of_lt_left p
  obtain ⟨i, hi, largest⟩ := peak ⟨j, hj⟩ a pos
  let C := |f i| / g i
  have hc : 0 ≤ C := div_nonneg (abs_nonneg _) (hg i hi)
  have upper : |f i| / d i ≤ C := by
    rcases (hg i hi).eq_or_lt with e | p
    · simp [C, hz i hi e.symm]
    · exact div_le_div_of_nonneg_left (abs_nonneg _) p (le_max_left ..)
  refine .inr ⟨i, hi, ?_⟩
  -- The excess over C * g is small at every point, hence also in the integral.
  rcases Attains.abs_sub_bound S false (p := fun i => i ∈ s) support
      (Sums.self S f lf)
      (Sums.mul_left S C (Sums.self S g lg)) with eq | ⟨x, hx, bound⟩
  · exact (half_le_self (abs_nonneg _)).trans_eq eq
  suffices small : |S f| - C * S g ≤ |S f| / 2 by
    rw [sub_le_comm, sub_half] at small
    exact small
  apply bound.trans
  rcases le_total (Summator.mass S * |f x|) a with low | high
  · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hc (hg x hx))) m.le).trans low
  · have dx : d x = g x := max_eq_left ((sub_nonpos.mpr high).trans (hg x hx))
    have le : |f x| ≤ C * d x :=
      (div_le_iff₀ (pos x hx)).mp ((largest x hx).trans upper)
    rw [dx] at le
    exact (mul_nonpos_of_nonneg_of_nonpos m.le (sub_nonpos.mpr le)).trans
      (half_pos (abs_pos.mpr zero)).le

/-- A legal hyperreal ratio has an internal representative on the hyperfinite support. -/
private theorem heval_comparison_point {f g : I → ℝˢ} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0) :
    0 ≤ heval μ g ∧ (heval μ f = 0 ∨ ∃ i ∈ s,
      |heval μ f| / 2 ≤ |f i| / g i * heval μ g) := by
  apply comparison_point (heval μ) lf lg hg hz
  intro ne a d _
  have legalRatio : Legal (fun i => |f i| / d i) := by
    unfold d
    legal
  obtain ⟨r, hr⟩ := legalRatio.on_supp μ
  rw [h.eq] at hr
  obtain ⟨i, hi, largest⟩ : ∃ i ∈ s, ∀ j ∈ s, r j ≤ r i := by
    standardize with ne
    exact Finset.exists_max_image _ r ne
  refine ⟨i, hi, fun j hj => ?_⟩
  rw [← hr j hj, ← hr i hi]
  exact largest j hj

instance hevalPlusBound (k) : Ascend (heval μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, ratio⟩⟩ :=
      heval_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2) (fun i hi e => by trop only [ok i hi, e])
    · trop only [zero, nonneg]
    · trop only [ratio, nonneg, ok i hi]

variable {G : Scale} [G.ModMass μ]

/-- On the testable support the positive denominator makes the residue ratio legal. -/
private theorem residue_comparison_point {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0) :
    0 ≤ reval μ g ∧ (reval μ f = 0 ∨ ∃ i ∈ s,
      |reval μ f| / 2 ≤ |f i| / g i * reval μ g) := by
  apply comparison_point (reval μ) lf lg hg hz
  intro ne a d pos
  obtain ⟨x, hx⟩ := ne
  have : Testable (SupportObj μ) := SlimSupport.test
  have : Nonempty (SupportObj μ) := ⟨isub x (HFinset.mem_pred.mpr (h.eq.symm ▸ hx))⟩
  have mem (i : SupportObj μ) : ival i ∈ s := h.eq ▸ HFinset.mem_pred.mp (ival_mem i)
  have legalRatio : Legal (fun i : SupportObj μ => |f (ival i)| / d (ival i)) := by
    simp only [div_eq_mul_inv]
    change Legal (fun i : SupportObj μ =>
      |f (ival i)| * Scale.invNZ (d (ival i)) (pos _ (mem i)).ne')
    unfold d
    legal
  obtain ⟨i, largest⟩ := legalRatio.exists_max
  refine ⟨ival i, mem i, fun j hj => ?_⟩
  simpa only [ival_isub] using largest (isub j (HFinset.mem_pred.mpr (h.eq.symm ▸ hj)))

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
