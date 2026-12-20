module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Load
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Filter

open ArithmeticFunction vonMangoldt Seed DirSeries Topology

private lemma reindex (f : ℕ → ℂ) (h : ∀ n, f n ≠ 0 → IsPrimePow n) :
    ∑' q, f (ppn q) = ∑' n, f n := by
  let e : PP ≃ {n : ℕ // IsPrimePow n} :=
    (Equiv.prodCongr (Equiv.refl _) Equiv.pnatEquivNat).trans Nat.Primes.prodNatEquiv
  have eq : ppn = Subtype.val ∘ e := by
    funext q
    rcases q with ⟨q,k⟩
    simp [ppn,e,PP.p,PP.k]
  rw [eq]
  exact (Subtype.val_injective.comp e.injective).tsum_eq (fun n hn =>
    ⟨e.symm ⟨n,h n hn⟩, by simp⟩)

lemma score_residue {m : ℕ} [NeZero m] {a : ZMod m} (ha : IsUnit a) :
    Score (fun p => if (p : ZMod m) = a then 1 else 0) (m.totient : ℂ)⁻¹ := by
  let E : Echo := ⟨fun q => if (ppn q : ZMod m) = a then 1 else 0,
    ⟨1, zero_le_one, fun q => by dsimp; split <;> simp⟩⟩
  have ee (q) : E q = if (ppn q : ZMod m) = a then 1 else 0 := rfl
  refine ⟨E, ⟨_, continuousOn_LFunctionResidueClassAux a, ?_⟩,
    Eventually.of_forall fun p => by simp [ee,ppn,PP.p,PP.k]⟩
  intro x hx
  rw [eqOn_LFunctionResidueClassAux ha hx, sub_add_cancel]
  rw [LSeries, ← reindex, ← (E.slope_hasSum hx).tsum_eq]
  · refine tsum_congr fun q => ?_
    rw [LSeries.term, ite_eq_right (ppn_pos q).ne', Complex.cpow_def_of_ne_zero (by
      exact_mod_cast (ppn_pos q).ne'),ee]
    by_cases h : (ppn q : ZMod m) = a
    · simp [residueClass,h]
      have lm : ArithmeticFunction.vonMangoldt (ppn q) = _ := (vonMangoldt_apply_pow q.k_pos.ne').trans
        (vonMangoldt_apply_prime q.p.prop)
      rw [wt, Complex.ofReal_log (by positivity), Complex.ofReal_natCast, neg_mul,
        Complex.exp_neg, mul_comm (x:ℂ), div_eq_mul_inv, lm]
      rfl
    · simp [residueClass,h]
  · intro n hn
    apply vonMangoldt_ne_zero_iff.mp
    intro h
    exact hn (by simp [LSeries.term,residueClass,h])
