/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Whit.Bloom
public import OAI.NumberTheory.RankCircuits.LT.Whit.Turn
public import OAI.NumberTheory.RankCircuits.LT.Whit.Twist
public import OAI.NumberTheory.RankCircuits.LT.Whit.Occurs
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

private lemma uniq {W : Amp (GL2 (Ade K))} (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W) (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g) (eq : voice f 1 = voice g 1) :
    f = g := by
  refine sub_eq_zero.mp ((hf.sub hg).taut good ac pad
    (by rw [Amp.act_sub _ hf.continuous hg.continuous, wf, wg]) ?_)
  rw [voice_sub hf.continuous hg.continuous, Pi.sub_apply, eq, sub_self]

theorem Occurs.attune {W} (good : ∀ p ∈ S, Good K p) (occ : Occurs S ω t) (pads : Pads S W) :
    ∀ᶠ n in atTop, Attuned S ω t (W n) := by
  obtain ⟨_, hf, nf⟩ := occ
  exact hf.tune_up good nf pads

/-- Fixed singers with the same tones are proportional. -/
theorem Singer.thin {W} (good : ∀ p ∈ S, Good K p)
    (ac : AllComplex K) (pad : Pad S W) (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g) (ng : g ≠ 0) :
    ∃ c : ℂ, f = c • g := by
  have ne : voice g 1 ≠ 0 := fun e => ng (hg.taut good ac pad wg e)
  refine ⟨
    voice f 1 / voice g 1,
    uniq good ac pad hf wf (hg.smul _) (by rw [Amp.act_smul _ _ hg.continuous, wg]) ?_
  ⟩
  rw [voice_smul _ hg.continuous, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ne]

theorem Singer.fixed {W} (good : ∀ p ∈ S, Good K p)
    (ac : AllComplex K) (pad : Pad S W) (hf : Singer S 1 t f) (wf : W.act f = f)
    (σ : K →+* K) (stable : ∀ p ∈ S, ∀ v : Spot K (some p), t p (v.under σ) = t p v)
    (push : W.push (GL2.map (Ade.map σ)) = W) :
    ∀ x, f (GL2.map (Ade.map σ) x) = f x := by
  change W.push (Ade.mapG σ) = W at push
  have H :=
    uniq good ac pad (hf.turn σ t (fun p hp v => (stable p hp v).symm))
      (by rw [Singer.turn_act hf.continuous, push, wf]) hf wf (hf.turn_voice σ)
  exact congrFun H
