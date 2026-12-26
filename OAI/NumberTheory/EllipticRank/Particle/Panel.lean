/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Certificate
public import OAI.NumberTheory.EllipticRank.Particle.Energy
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Sparse panels by cyclic averaging

Divide the tapes into `n` blocks of size `R ^ 3`. In each cyclic shift,
a task draws from the average of its assigned block. A tape replacement
therefore affects just one marginal per shift, with weight `1 / R ^ 3`.
The tangent tests turn this into at most `1 / R ^ 6` extra squared error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

abbrev Block := Fin g.n
abbrev Sample := Fin (g.R ^ 3)
abbrev Position := g.Block × g.Sample
abbrev Panel := g.Position → g.Tape

theorem card_position : Fintype.card g.Position = g.n * g.R ^ 3 := by simp [Position, Block, Sample]

def blockAt (u : g.Block) : g.I ≃ g.Block :=
  (Fintype.equivFin g.I).trans (Equiv.addLeft u)

def profile (y : g.Panel) (t : ℕ) (u : g.Block) : g.Lots := fun i =>
  (fair g.Sample).bind fun s => y (g.blockAt u i, s) t i

private def conditionalTest (x : g.Lots) i (f : g.Row → ℝ) (c : g.C) :=
  (joint x).eval fun a => f (Function.update a i c)

/-- Exact change of a row average when replacing one tape. -/
private theorem eval_replace (y z : g.Panel) (v : g.Position) (off : ∀ p, p ≠ v → z p = y p)
    (t : ℕ) (u : g.Block) (i : g.I) (hi : g.blockAt u i = v.1) (f : g.Row → ℝ) :
    let x := g.profile y t u
    (joint (g.profile z t u)).eval f - (joint x).eval f =
      ((z v t i).eval (g.conditionalTest x i f) - (y v t i).eval (g.conditionalTest x i f)) /
        (g.R : ℝ) ^ 3 := by
  intro x
  have h j (hj : j ≠ i) : g.profile z t u j = x j := by
    have hne : g.blockAt u j ≠ v.1 := by rw [← hi]; exact (g.blockAt u).injective.ne hj
    simp [profile, x, fun s => off (g.blockAt u j, s) (by simp [Prod.ext_iff, hne])]
  rw [resample _ x i h, resample x x i (fun _ _ => rfl)]
  let F (a : g.Panel) (s : g.Sample) := (a (g.blockAt u i, s) t i).eval (g.conditionalTest x i f)
  change (fair g.Sample).eval (F z) - (fair g.Sample).eval (F y) = _
  rw [← FMeasure.eval_sub, eval_fair, sum_eq_single_of_mem v.2 (mem_univ _)]
  · simp [F, hi, Sample]
  · intro s _ hs
    dsimp only [F]
    rw [off _ (by simp [Prod.ext_iff, hs]), sub_self]

def tapeWidth (d H : ℕ) := (d + g.n + 1) * H

variable {K : Type} [Fintype K]

private theorem install {H B} (can : g.Can B H)
    (F : ℕ → K → g.Row → ℝ) (y : g.Panel) (v : g.Position) (hv : y v = g.x) :
    ∃ z : g.Panel, (∀ p, p ≠ v → z p = y p) ∧
      g.Cert B (g.tapeWidth (Fintype.card K) H) (z v) ∧
      ∀ t, t < g.R → ∀ u,
        (∀ k, (joint (g.profile z t u)).eval (F t k) = (joint (g.profile y t u)).eval (F t k)) ∧
        ∀ j, g.loss (g.profile z t u) t j ≤
          g.loss (g.profile y t u) t j + (1 / (g.R : ℝ) ^ 3) ^ 2 := by
  -- Task i uses the block of v at just one shift u. Pull the given tests
  -- and the current tangents back to that task of the replacement tape.
  let G t u (k : K ⊕ g.I) := k.elim (F t) (g.tangent (g.profile y t u) t)
  obtain ⟨a, cert, eq⟩ := can fun k : K ⊕ g.I => fun t i =>
    let u := v.1 - Fintype.equivFin g.I i
    g.conditionalTest (g.profile y t u) i (G t u k)
  let z := Function.update y v a
  have zv : z v = a := Function.update_self ..
  have off p (hp : p ≠ v) : z p = y p := Function.update_of_ne hp ..
  rw [Fintype.card_sum] at cert
  refine ⟨z, off, by rw [zv]; exact cert, fun t ht u => ?_⟩
  let i := (g.blockAt u).symm v.1
  have hi : g.blockAt u i = v.1 := Equiv.apply_symm_apply ..
  have hu : v.1 - Fintype.equivFin g.I i = u := sub_eq_of_eq_add hi.symm
  have keep k : (joint (g.profile z t u)).eval (G t u k) =
      (joint (g.profile y t u)).eval (G t u k) := by
    rw [← sub_eq_zero, g.eval_replace y z v off t u i hi, zv, hv]
    have e := eq t ht i k
    dsimp only at e
    rw [hu] at e
    rw [e, sub_self, zero_div]
  refine ⟨fun k => keep (.inl k), fun j => g.loss_step _ _ t j (keep (.inr j)) ?_⟩
  intro c
  unfold Q
  rw [g.eval_replace y z v off t u i hi, abs_div, abs_of_nonneg (by positivity : 0 ≤ (g.R : ℝ) ^ 3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let f := g.conditionalTest (g.profile y t u) i (fun a => g.hit j (Function.update a j c))
  have nn (p : FProb g.C) : 0 ≤ p.eval f :=
    p.nonneg fun _ => (joint _).nonneg fun _ => g.hit_nonneg ..
  have ub (p : FProb g.C) : p.eval f ≤ 1 := eval_le _ fun _ => eval_le _ fun _ => g.hit_le ..
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (nn _)).trans (ub _), (sub_le_self _ (nn _)).trans (ub _)⟩

/-- Preserve all given row tests exactly and control every conditional error. -/
theorem panel {H B} (can : g.Can B H) (F : ℕ → K → g.Row → ℝ) :
    ∃ y : g.Panel, (∀ v, g.Cert B (g.tapeWidth (Fintype.card K) H) (y v)) ∧
      ∀ t, t < g.R → ∀ u,
        (∀ k, (joint (g.profile y t u)).eval (F t k) = (g.dense t).eval (F t k)) ∧
        ∀ i, g.loss (g.profile y t u) t i ≤ 1 / (g.R : ℝ) ^ 2 := by
  let cert := g.Cert B (g.tapeWidth (Fintype.card K) H)
  suffices ∀ s : Finset g.Position, ∃ y : g.Panel,
      (∀ v ∈ s, cert (y v)) ∧ (∀ v ∉ s, y v = g.x) ∧
      ∀ t, t < g.R → ∀ u,
        (∀ k, (joint (g.profile y t u)).eval (F t k) = (g.dense t).eval (F t k)) ∧
        ∀ i, g.loss (g.profile y t u) t i ≤ s.card * (1 / (g.R : ℝ) ^ 3) ^ 2 by
    obtain ⟨y, h, -, e⟩ := this univ
    refine ⟨y, fun v => h v (mem_univ _), fun t ht u =>
      ⟨(e t ht u).1, fun i => ((e t ht u).2 i).trans ?_⟩⟩
    rw [card_univ, card_position, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (g.R : ℝ) * g.R ^ 3 * (1 / g.R ^ 3) ^ 2 := by gcongr; exact g.ok.many
      _ = _ := by have := g.Rpos; field_simp
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => g.x, by simp, fun _ _ => rfl, fun t _ u => ?_⟩
    have eq : g.profile (fun _ => g.x) t u = g.x t := by
      funext i
      exact (FProb.mk.injEq ..).mpr (FMeasure.ext (funext fun f =>
        (fair g.Sample).eval_const ((g.x t i).eval f)))
    rw [eq]
    exact ⟨fun _ => rfl, fun _ => by simp [loss, q]⟩
  | @insert p s hp ih =>
    obtain ⟨y, h, pre, e⟩ := ih
    obtain ⟨z, off, a, k⟩ := g.install can F y p (pre p hp)
    refine ⟨z, ?_, ?_, fun t ht u => ?_⟩
    · intro v hv
      obtain rfl | hv := mem_insert.mp hv
      · exact a
      · rw [off _ (by rintro rfl; contradiction)]
        exact h v hv
    · intro v hv
      simp only [mem_insert, not_or] at hv
      rw [off v hv.1, pre v hv.2]
    · refine ⟨fun j => ((k t ht u).1 j).trans ((e t ht u).1 j),
        fun i => ((k t ht u).2 i).trans ?_⟩
      rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ((e t ht u).2 i) le_rfl
