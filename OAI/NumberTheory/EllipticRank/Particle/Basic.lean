/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.FMeasure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

variable {I J : Type}

theorem eval_mul_right (μ : FMeasure I) (f : I → ℝ) (a : ℝ)
    : μ.eval (fun i => f i * a) = μ.eval f * a := by
  rw [mul_comm, ← μ.eval_mul]
  exact μ.congr fun _ _ => mul_comm ..

theorem eval_le (P : FProb I) {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : P.eval f ≤ a :=
  (P.mono h).trans_eq (P.eval_const a)

theorem on_supp
    (μ : FMeasure I) {p : I → Prop} (h : ∀ f : I → ℝ, (∀ i, p i → f i = 0) → μ.eval f = 0)
    : ∀ i ∈ μ.supp, p i := by
  intro i hi
  by_contra a
  exact μ.mem_supp_iff.mp hi
    (h (fun j => if i = j then 1 else 0) fun j hj => ite_eq_right fun (e : i = j) => a (e ▸ hj))

theorem supp_map_univ [Fintype I] (μ : FMeasure I) (f : I → J) :
    (μ.map f).supp ⊆ univ.image f := by
  intro j hj
  refine on_supp _ (p := fun k => k ∈ univ.image f) ?_ j hj
  intro g h
  exact (μ.congr fun i _ => h _ (mem_image_of_mem f (mem_univ i))).trans μ.eval_zero

/-- Every point of the support of a mixture comes from a contributing measure. -/
theorem mem_bind (μ : FMeasure I) (ν : I → FMeasure J) {j} (hj : j ∈ (μ.bind ν).supp) :
    ∃ i ∈ μ.supp, j ∈ (ν i).supp := by
  by_contra! absent
  apply (μ.bind ν).mem_supp_iff.mp hj
  rw [FMeasure.weight_bind, ← μ.eval_zero]
  refine μ.congr fun i hi => ?_
  simpa only [FMeasure.mem_supp_iff, not_ne_iff] using absent i hi

theorem card_bind {μ : FMeasure I} {ν : I → FMeasure J} {n}
    (hν : ∀ i ∈ μ.supp, (ν i).supp.card ≤ n) :
    (μ.bind ν).supp.card ≤ μ.supp.card * n := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul _ _ _ hν)
  exact fun _ hj => mem_biUnion.mpr (mem_bind μ ν hj)

variable (I) [Fintype I] [Nonempty I]

def fair := FProb.uniform (univ : Finset I) univ_nonempty

theorem eval_fair (f) : (fair I).eval f = (∑ i, f i) / Fintype.card I := (FProb.eval_uniform ..)

theorem fair_perm (e : Equiv.Perm I) (f : I → ℝ)
    : (fair I).eval f = (fair I).eval (fun i => f (e i)) := by
  rw [eval_fair, eval_fair, Equiv.sum_comp]
