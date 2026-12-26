/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Couple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

variable {P Q I : Type} [Finite P] [Nonempty P] [Finite Q] [Nonempty Q]
variable [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
open Finset

/-- TV bound across independent readings. -/
lemma mutual_tv {X : ∀ i, P → T i} {Y : ∀ i, Q → T i}
    (x : Mutual X) (y : Mutual Y) :
    (law fun p i => X i p).tv (law fun q i => Y i q) ≤
      ∑ i, (law (X i)).tv (law (Y i)) := by
  let restrict {R : Type} (Z : ∀ i, R → T i) (s : Finset I) (r : R) (i : I) (_ : i ∈ s) :=
    Z i r
  suffices bound : ∀ s, (law (restrict X s)).tv (law (restrict Y s)) ≤
      ∑ i ∈ s, (law (X i)).tv (law (Y i)) by
    let readAll (v : ∀ i ∈ (univ : Finset I), T i) (i : I) := v i (mem_univ i)
    exact (Prob.tv_map (law (restrict X univ)) (law (restrict Y univ)) readAll).trans (bound univ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have empty {R : Type} (Z : ∀ i, R → T i) :
        restrict Z ∅ = fun _ i hi => (notMem_empty i hi).elim := by
      funext _ i hi
      exact (notMem_empty i hi).elim
    have eq : law (restrict X ∅) = law (restrict Y ∅) := by
      rw [empty, empty]
      exact Prob.ext fun f => by simp [law]
    rw [eq, Prob.tv_self, sum_empty]
  | insert i s hi ih =>
    -- The new coordinate is independent of the reading on s.
    have splitLaw {R : Type} [Finite R] [Nonempty R] (Z : ∀ i, R → T i) (h : Mutual Z) :
        (law (restrict Z (insert i s))).map (insertPiProdEquiv T hi) =
          (law (Z i)).prod (law (restrict Z s)) := by
      change Indep (Z i) (restrict Z s)
      exact (h s).symm.of (fun _ _ e => congrFun e ⟨i, hi⟩)
        (fun _ _ e => funext fun j => funext fun hj => congrFun e ⟨j, hj⟩)
    rw [← Prob.tv_equiv _ _ (insertPiProdEquiv T hi), splitLaw X x, splitLaw Y y, sum_insert hi]
    exact (Prob.tv_prod ..).trans (add_le_add le_rfl ih)
