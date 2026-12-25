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

variable {I : Obj} (μ : HMeasure I) [SlimSupport μ]

/-- If a legal function is nonnegative on the support and has zero hyperreal
integral, it vanishes on the support. -/
private theorem zero_on_support {g : I → ℝˢ} (lg : Legal g)
    (hg : ∀ i ∈ supp μ, 0 ≤ g i) (h : heval μ g = 0) :
    ∀ i ∈ supp μ, g i = 0 := by
  obtain ⟨a, ha⟩ := lg.on_supp μ
  rw [heval_eq_eval μ a ha] at h
  have hn : ∀ i ∈ supp μ, 0 ≤ a i := fun i hi => (ha i hi).symm ▸ hg i hi
  suffices ∀ i ∈ supp μ, a i = 0 from fun i hi => (ha i hi).symm.trans (this i hi)
  standardize with h hn
  intro i hi
  by_contra ne
  have lt := μ.mono_on_strict (f := fun _ => 0) hn ⟨i, hi, lt_of_le_of_ne (hn i hi) (Ne.symm ne)⟩
  rw [μ.eval_zero, h] at lt
  exact lt_irrefl _ lt

/-- For nonzero integral of `f` and `g` nonnegative on the support, one support
point satisfies both the size bound and the cross-product inequality.
The latter avoids division even when the integral of `g` vanishes. -/
private theorem comparison_point {f g : I → ℝˢ} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ supp μ, 0 ≤ g i) (hf : heval μ f ≠ 0) :
    ∃ i ∈ supp μ, |heval μ f| ≤ 2 * mass μ * |f i| ∧
      |heval μ f| * g i ≤ 2 * heval μ g * |f i| := by
  rcases heval_bounds μ lf with z | ⟨m, _⟩
  · exact (hf z.2).elim
  let F := |heval μ f|
  let B := heval μ g
  have hF : F ≤ heval μ (fun i => |f i|) := by
    apply abs_le'.mpr
    constructor
    · exact heval_mono μ lf (by legal) fun i => le_abs_self _
    · have h := heval_mono μ (f := fun i => -1 * f i) (g := fun i => |f i|)
        (by legal) (by legal) (fun i => by simpa using neg_le_abs (f i))
      rwa [heval_mul μ _ lf, neg_one_mul] at h
  have pos : 0 < F := abs_pos.mpr hf
  have hB : 0 ≤ B := by
    rw [← heval_zero μ]
    exact heval_mono_on μ (by legal) lg hg
  rcases hB.eq_or_lt with zero | positive
  · rcases heval_bounds μ (f := fun i => |f i|) (by legal) with h | ⟨_, _, _, i, hi, _, bound⟩
    · exact (pos.not_ge (hF.trans h.2.le)).elim
    refine ⟨i, hi, ?_, ?_⟩
    · exact (hF.trans bound).trans (by cash only [m])
    · have eq : heval μ g = 0 := zero.symm
      rw [zero_on_support μ lg hg eq i hi, eq, mul_zero, mul_zero, zero_mul]
  -- The integral of 2B|f| - Fg is at least BF. Choose a point where
  -- this function is at least its mean.
  rcases heval_bounds μ (f := fun i => 2 * B * |f i| - F * g i) (by legal) with
    h | ⟨_, _, _, i, hi, _, bound⟩
  · exact (m.ne' h.1).elim
  rw [heval_sub μ (by legal) (by legal), heval_mul μ _ (by legal), heval_mul μ _ lg] at bound
  have lower : B * F ≤ mass μ * (2 * B * |f i| - F * g i) := by
    apply le_trans _ bound
    change B * F ≤ 2 * B * _ - F * B
    cash -zeta only [positive, hF]
  refine ⟨i, hi, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ positive).mp
    calc
      B * F ≤ mass μ * (2 * B * |f i| - F * g i) := lower
      _ ≤ mass μ * (2 * B * |f i|) := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg pos.le (hg i hi))) m.le
      _ = B * (2 * mass μ * |f i|) := by ring
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((mul_pos positive pos).le.trans lower) m)

variable {μ} {s} [h : Support μ s]

instance hevalPlusBound (k) : Ascend (heval μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    have hg : ∀ i ∈ supp μ, 0 ≤ g i := fun i hi => (ok i (h.eq ▸ hi)).2
    have nonneg : 0 ≤ heval μ g := by
      rw [← heval_zero μ]
      exact heval_mono_on μ (by legal) lg hg
    refine ⟨?_, nonneg⟩
    by_cases zero : heval μ f = 0
    · rw [zero]
      exact Grow.zero _
    obtain ⟨i, hi, size, ratio⟩ := comparison_point μ lf lg hg zero
    trop only [zero, size, ratio, nonneg, ok i (h.eq ▸ hi)]

variable {G : Scale} [G.ModMass μ]

/-- The size bound ensures that the selected numerator survives passage to residues. -/
private theorem residue_comparison_point {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    0 ≤ reval μ g ∧ (reval μ f = 0 ∨
      ∃ i ∈ s, f i ≠ 0 ∧ |reval μ f| * g i ≤ 2 * reval μ g * |f i|) := by
  rw [← h.eq] at hg ⊢
  constructor
  · rw [← reval_zero μ]
    exact reval_mono_on μ (by legal) lg hg
  by_cases hf : reval μ f = 0
  · exact .inl hf
  right
  obtain ⟨a, ha⟩ := lf.approxRes_on μ
  obtain ⟨b, hb⟩ := lg.approxRes_on μ
  -- Absolute values give a nonnegative representative even at zeros of g.
  have hb' : ∀ i ∈ supp μ, |b i| =ₐ[G.v] (g i).val := by
    intro i hi
    rtrop only [hb i hi, hg i hi]
  have A := reval_approx_on μ (by legal) ha
  have B := reval_approx_on μ (by legal) hb'
  have nz : heval μ a ≠ 0 := by rtrop only [A, hf]
  obtain ⟨i, hi, size, ratio⟩ := comparison_point μ (f := a) (g := fun i => |b i|)
    (by legal) (by legal) (fun _ _ => abs_nonneg _) nz
  refine ⟨i, hi, ?_, ?_⟩
  · rtrop only [A, hf, size, ha i hi, G.mod_mass μ]
  · have ma : G.Mod (a i) := by rtrop only [ha i hi]
    have mb : G.Mod |b i| := by rtrop only [hb' i hi]
    have mA : G.Mod (heval μ a) := by rtrop only [A]
    have mB : G.Mod (heval μ (fun i => |b i|)) := by rtrop only [B]
    have two : G.Mod 2 := by trop
    have le := (Scale.res_le_iff (mA.abs.mul mb) ((two.mul mB).mul ma.abs)).mpr
      (AlmostLE.of_le ratio)
    rw [Scale.res_mul mA.abs mb, Scale.res_mul (two.mul mB) ma.abs,
      Scale.res_mul two mB, Scale.res_abs mA, Scale.res_abs ma, Scale.res_ofNat,
      Scale.res_eq A, Scale.res_eq B, Scale.res_eq (ha i hi), Scale.res_eq (hb' i hi)] at le
    exact le

instance revalPlusBound (k) : Ascend (reval (G := G) μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, nz, ratio⟩⟩ :=
      residue_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2)
    · trop only [zero, nonneg]
    · trop only [nz, ratio, nonneg, ok i hi]

instance revalTotLittle (k) : Ascend (reval (G := G) μ) (TotLittle k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, nz, ratio⟩⟩ :=
      residue_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2)
    · trop only [zero, nonneg]
    · trop only [nz, ratio, nonneg, ok i hi]

end OAI.NumberTheory.RankCircuits.Tally
