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

include h in
/-- A nonnegative integrand that is positive at a support point has positive integral. -/
private theorem heval_pos_on {g : I → ℝˢ} (lg : Legal g) (hg : ∀ i ∈ s, 0 ≤ g i)
    {i : I} (hi : i ∈ s) (pos : 0 < g i) : 0 < heval μ g := by
  rw [← h.eq] at hg hi
  obtain ⟨b, hb⟩ := lg.on_supp μ
  have nonneg : ∀ j ∈ supp μ, 0 ≤ b j := fun j hj => (hb j hj).symm ▸ hg j hj
  rw [heval_eq_eval μ b hb]
  rw [← hb i hi] at pos
  standardize with nonneg hi pos
  rw [← μ.eval_zero]
  exact μ.mono_on_strict nonneg ⟨i, hi, pos⟩

/-- Subtract a multiple of `g` that costs at most half the absolute integral of `f`.
At the point witnessing the remaining excess, `f` is large enough to control
both the absolute integral and its comparison with the integral of `g`. -/
private theorem heval_comparison_point {f g : I → ℝˢ} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    0 ≤ heval μ g ∧ (heval μ f = 0 ∨ ∃ i ∈ s,
      |heval μ f| / 2 ≤ mass μ * |f i| ∧ |heval μ f| / 2 * g i ≤ |f i| * heval μ g) := by
  have nonneg : 0 ≤ heval μ g := by
    rw [← heval_zero μ]
    exact heval_mono_on μ (by legal) lg fun i hi => hg i (h.eq ▸ hi)
  refine ⟨nonneg, ?_⟩
  by_cases zero : heval μ f = 0
  · exact .inl zero
  let a := |heval μ f| / 2
  have pos : 0 < a := half_pos (abs_pos.mpr zero)
  let C := a / heval μ g
  have lower : a ≤ |heval μ f| - C * heval μ g := by
    rw [le_sub_comm]
    unfold C a
    rw [sub_half]
    rcases nonneg.eq_or_lt with z | p
    · rw [← z, mul_zero]
      exact pos.le
    · exact (div_mul_cancel₀ _ p.ne').le
  rcases Attains.abs_sub_bound (heval μ) false (p := fun j => j ∈ s) (fun _ hj => hj)
      (Sums.self _ f lf) (Sums.mul_left _ C (Sums.self _ g lg)) with eq | ⟨i, hi, bound⟩
  · exact (ne_of_gt (pos.trans_le lower) (sub_eq_zero.mpr eq)).elim
  have excess : a ≤ mass μ * (|f i| - C * g i) := lower.trans bound
  refine .inr ⟨i, hi, ?_, ?_⟩
  · have small := mul_nonneg (div_nonneg pos.le nonneg) (hg i hi)
    exact excess.trans (mul_le_mul_of_nonneg_left (sub_le_self _ small) (mass_nonneg μ))
  · rcases (hg i hi).eq_or_lt with z | p
    · rw [← z, mul_zero]
      exact mul_nonneg (abs_nonneg _) nonneg
    have gap : C * g i < |f i| :=
      sub_pos.mp (pos_of_mul_pos_right (pos.trans_le excess) (mass_nonneg μ))
    apply (div_le_iff₀ (heval_pos_on (μ := μ) lg hg hi p)).mp
    rw [← div_mul_eq_mul_div]
    exact gap.le

instance hevalPlusBound (k) : Ascend (heval μ) (PlusBound k) where
  Along p := ∀ i ∈ s, p i
  surely b i _ := b i
  lift _ {f g} lf lg ok := by
    obtain ⟨nonneg, zero | ⟨i, hi, large, ratio⟩⟩ :=
      heval_comparison_point (μ := μ) (s := s) (f := f) (g := g) lf lg
        (fun i hi => (ok i hi).2)
    · trop only [zero, nonneg]
    · trop only [large, ratio, nonneg, ok i hi]

variable {G : Scale} [G.ModMass μ]

/-- Moderate mass keeps the witness nonzero in the residue field when the
integral of `f` is nonzero. The common-zero hypothesis then permits cancellation. -/
private theorem residue_comparison_point {f g : I → G.R} (lf : Legal f) (lg : Legal g)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hz : ∀ i ∈ s, g i = 0 → f i = 0) :
    0 ≤ reval μ g ∧ (reval μ f = 0 ∨ ∃ i ∈ s,
      |reval μ f| / 2 ≤ |f i| / g i * reval μ g) := by
  obtain ⟨a, ha⟩ := lf.approxRes_on μ
  obtain ⟨b, hb⟩ := lg.approxRes_on μ
  have hb' : ∀ i ∈ supp μ, |b i| =ₐ[G.v] (g i).val := by
    intro i hi
    rtrop only [hb i hi, hg i (h.eq ▸ hi)]
  have ea := reval_approx_on μ (by legal) ha
  have eb := reval_approx_on μ (g := fun i => |b i|) (by legal) hb'
  obtain ⟨nonneg, point⟩ := heval_comparison_point (μ := μ) (s := s)
    (f := a) (g := fun i => |b i|) (by legal) (by legal) (fun i _ => abs_nonneg _)
  refine ⟨by rtrop only [nonneg, eb], ?_⟩
  by_cases zero : reval μ f = 0
  · exact .inl zero
  rcases point with eq | ⟨i, hi, large, ratio⟩
  · exact (zero (by rtrop only [eq, ea])).elim
  have mem : i ∈ supp μ := h.eq.symm ▸ hi
  have pos : 0 < g i := by
    refine (hg i hi).lt_of_ne fun e => zero ?_
    rtrop only [large, ea, ha i mem, hz i hi e.symm, G.mod_mass μ]
  refine .inr ⟨i, hi, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  -- Pass the two products to residues before dividing by the positive denominator.
  have half : (|reval μ f| / 2).val =ₐ[G.v] |heval μ a| / 2 := by
    rtrop only [ea]
  have term : (|f i|).val =ₐ[G.v] |a i| := by
    rtrop only [ha i mem]
  apply Scale.R.le_iff.mpr
  calc
    (|reval μ f| / 2).val * (g i).val =ₐ[G.v] |heval μ a| / 2 * |b i| :=
      half.mul (hb' i mem).symm (|reval μ f| / 2).mod (g i).mod
    _ ≤ |a i| * heval μ (fun j => |b j|) := ratio
    _ =ₐ[G.v] (|f i|).val * (reval μ g).val :=
      (term.mul eb.symm (|f i|).mod (reval μ g).mod).symm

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
