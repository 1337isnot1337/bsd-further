/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Fresh
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open DeskTheory.Proof XCfg Set

variable {C : Costs S K} {L : XKit C}

variable [WAPI]
open Filter XKit

lemma rims (E : XEstate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      ∀ r ∈ N, solo (st y) a id r = 0 ∧ y.Wall (frame a) (dual ι r) id := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨x, Desk.Carries.refl x id, le_rfl, by simp, by simp⟩
  | @insert r N ne ih =>
    simp only [Finset.mem_insert, not_or] at nz
    obtain ⟨y,j,h,p,b⟩ := ih nz.2
    let hy := (st y).ready
    let T := tap (K := K) a (@id α) r
    have g : T.Good := good_record
    let z := L.desk (hy.upgrade g)
    have nr : dual ι r ≠ 0 := by simpa using Ne.symm nz.1
    have v : Flank y (frame a) (dual ι r) id z := E.flank_reel hy (frame a) _ nr id
    refine ⟨z,j.trans v.carry,(v.liquid 0).trans h, ?_, ?_⟩
    · rw [Finset.sum_insert ne, add_mul, add_comm, ← sub_add_sub_cancel x.e y.e z.e]
      exact add_le_add p v.loss
    intro q mq
    rcases Finset.mem_insert.mp mq with rfl | m
    · refine ⟨le_antisymm ((hy.upgrade_base .cold g g zero_le_one).trans ?_) (solo_nonneg ..),
        v.wall⟩
      rw [scale_one,one_mul,sub_nonpos]
      apply le_of_eq
      refine hy.roll.record_free _ g (.of_forall fun s => XRD.holds ?_)
      rw [XReel.trial_cfg]
      exact (holds_record.pull _).add_left
    refine ⟨le_antisymm ?_ (solo_nonneg ..), (b q m).2.carry v.carry⟩
    exact (hy.upgrade_na (by constructor) g good_record).trans (b q m).1.le

lemma castwalls (E : XEstate L) (x : Desk L.setup α) (a : Chart S ι)
    (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p, p ∈ k.cone ↔ ∀ f ∈ N, f p ≤ 0) :
    ∃ y : Desk L.setup α,
      x.Carries id y id ∧ y.ht ≤ x.ht ∧
      x.e - y.e ≤ (∑ r ∈ N, flankFee (frame a) (dual ι r)) * rangeLog (@id α) ∧
      Hue a (st y) k id ∧ ∀ f, Haze a k y f := by
  obtain ⟨y,j,h,p,b⟩ := rims E x a N nz
  exact ⟨y,j,h,p,hue_walls N (fun p => (exactly p).mpr) (fun f m => (b f m).1),
    fun f => haze_walls N nz exactly (fun g m => (b g m).2.comp f)⟩

end OAI.NumberTheory.EllipticRank.ANG
