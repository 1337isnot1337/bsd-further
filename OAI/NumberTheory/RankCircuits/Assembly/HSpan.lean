/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: omit unused section variable. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Mixing
public import OAI.NumberTheory.RankCircuits.Mean
public import OAI.NumberTheory.RankCircuits.NSA.Extrema
public import OAI.NumberTheory.RankCircuits.NSA.HMeasure
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Growth NSA
open scoped Topology


namespace HSpan

variable {I : Obj} [Testable I] (μ : HMeasure I)

open HMeasure

def Extends (M : Span I) : Prop :=
  ∀ (F : I → ℝ), Mean.Bounded F → ∀ (f : I → ℝˢ), Legal f → (∀ i, std (F i) ≤ₐ[2] f i) →
    std (M.eval F) ≤ₐ[2] heval μ f

/-- For positive standard mass, normalize by the mass and use the bounded test criterion.
A test has a legal minorant with nonnegative hyperintegral, up to infinitesimals. -/
theorem exists_extends {d : ℝ} (hd : 0 < d) (hm : mass μ = std d) : ∃ M, Extends μ M := by
  let Test (F : I → ℝ) := ∃ f : I → ℝˢ, Legal f ∧
    (∀ i, f i ≤ₐ[2] std (F i)) ∧ (0 : ℝˢ) ≤ₐ[2] heval μ f
  obtain ⟨M,hM⟩ := Mean.exists_by_tests Test
    ⟨fun _ => 0, by legal, fun _ => AlmostLE.refl _, by rw [heval_zero]; exact AlmostLE.refl _⟩
    (by
      rintro F G ⟨f,hf,h,r⟩ ⟨g,hg,k,t⟩
      refine ⟨fun i => f i + g i, by legal, fun i => ?_, ?_⟩
      · rw [Pi.add_apply, std_add]
        exact (h i).add (k i)
      · rw [heval_add μ hf hg]
        simpa using r.add t)
    (by
      rintro F ⟨f,hf,h,r⟩ b hb
      have ub (i) : f i ≤ₐ[2] std b := (h i).trans (.of_le (std_strictMono.monotone (hb i)))
      obtain ⟨c,hc,_,k⟩ :=
        (show Legal (fun i => max (f i - std b) 0) by legal).exists_tiny_bound (G:=⊥)
          (fun i => by trop only [ub i])
      have l := heval_mono μ hf (show Legal (fun _ : I => std b + c) by legal)
        (fun i => by trop only [k i])
      rw [heval_const,hm,mul_add] at l
      apply nonneg_of_mul_nonneg_right _ hd
      rw [HasSt.zero.le (HasSt.of_std (d * b)),std_mul]
      trop only [l,r,hc])
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := M.avg, map_add' := M.add, map_smul' := M.const_mul }
  let S : Span I := {
    eval := d • L
    pos := fun f c h => mul_nonneg hd.le (M.ge_const (f:=f)
      ⟨c,fun i => (abs_of_nonneg (h i).1).trans_le (h i).2⟩ (fun i => (h i).1)) }
  refine ⟨S, fun F hF f hf h => ?_⟩
  have upper (b : ℝ) (hb : heval μ f ≤ std b) : d * M.avg F ≤ b := by
    have ht : Test (fun i => b / d - F i) := by
      refine ⟨fun i => std (b / d) - f i, by legal, fun i => ?_, ?_⟩
      · rw [std_sub]
        trop only [h i]
      · rw [heval_sub μ (by legal) hf, heval_const, hm, ← std_mul, mul_div_cancel₀ _ hd.ne']
        exact .of_le (sub_nonneg.mpr hb)
    have z := hM _ ht ((Mean.Bounded.const _).sub hF)
    rw [Mean.sub, Mean.const] at z
    exact (le_div_iff₀' hd).mp (sub_nonneg.mp z)
  apply tiny_of_le_real
  intro c hc
  change |max (std (d * M.avg F) - heval μ f) 0| ≤ std c
  have hi : ¬ heval μ f ≤ std (d * M.avg F - c) :=
    fun hx => (sub_lt_self _ hc).not_ge (upper _ hx)
  rw [std_sub] at hi
  shadow_part ℝˢ at hc
  trop only [hi,hc]

variable {μ}

omit [Testable I] in
lemma bdd_of_st (F : I → ℝ) (f : I → ℝˢ) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    Mean.Bounded F := by
  obtain ⟨c,hc,_,b⟩ := hf.exists_mod_bound (G:=⊥) (fun i => by trop only [h i])
  exact ⟨sts c,fun i => ((h i).abs.le (has_sts (by trop only [hc]))).mpr (.of_le (b i))⟩

lemma Extends.eq {M : Span I} (hm : Extends μ M)
    (F : I → ℝ) (f : I → ℝˢ) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    HasSt (heval μ f) (M.eval F) := by
  have b := bdd_of_st F f hf h
  have l := hm F b f hf (fun i => by trop only [h i])
  have r := hm (-F) b.neg (fun i => 0 - f i) (by legal)
    (fun i => by rw [Pi.neg_apply,std_neg]; trop only [h i])
  rw [map_neg,std_neg,heval_sub _ (by legal) hf, heval_zero] at r
  trop only [l,r]
