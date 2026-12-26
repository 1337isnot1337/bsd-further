/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Panel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

private def entry (i : g.I) (c : g.C) (a : g.Row) := if a i = c then g.hit i a else 0

private theorem formula (s : g.I → Finset g.C) (P : g.Plan)
    (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s i) (w : g.Cost)
    : P.eval (g.incur w) = ∑ i, ∑ c ∈ s i, P.eval (g.entry i c) * w i c := by
  have e : P.eval (g.incur w) = P.eval (fun a => ∑ i, ∑ c ∈ s i, g.entry i c a * w i c) := by
    refine P.congr fun a ha => sum_congr rfl (fun i _ => ?_)
    simp [entry, h a ha]
  rw [e]
  simp only [FMeasure.eval_sum, eval_mul_right]

variable {K : Type} [Fintype K]

/-- Keep an entry only for colors that can occur at the given task. -/
theorem scatter (F : K → g.Row → ℝ) (P : g.Plan)
    (s : g.I → Finset g.C) (h : ∀ a ∈ P.supp, ∀ i, a i ∈ s i)
    : ∃ D : g.Plan,
      D.supp.card ≤ Fintype.card K + (∑ i, (s i).card) + 1 ∧ (∀ k, D.eval (F k) = P.eval (F k))
        ∧ ∀ w, D.eval (g.incur w) = P.eval (g.incur w) := by
  obtain ⟨D, sub, num, e⟩ :=
    thin P (fun k : K ⊕ (Σ i, ↥(s i)) => k.elim F (fun p => g.entry p.1 p.2))
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe] at num

  refine ⟨D, num, fun k => e (.inl k), fun w => ?_⟩
  rw [g.formula s D (fun a ha => h a (sub ha)), g.formula s P h]
  exact sum_congr rfl fun i _ =>
    sum_congr rfl fun c hc => congrArg (· * w i c) (e (.inr ⟨i, ⟨c, hc⟩⟩))

def pool (y : g.Panel) (t : ℕ) : g.Plan :=
  (fair g.Block).bind fun u => joint (g.profile y t u)

theorem eval_pool (y : g.Panel) t f :
    (g.pool y t).eval f = (fair g.Block).eval (fun u => (joint (g.profile y t u)).eval f) :=
  rfl

/-- For each task, averaging over shifts visits each block once. -/
theorem exposure (y : g.Panel)
    (small : ∀ t, t < g.R → ∀ u i, g.loss (g.profile y t u) t i ≤ 1 / (g.R : ℝ) ^ 2)
    {w : g.Cost} (hw : g.Box w) {B} (hb : ∀ v, g.bill (y v) w ≤ g.R * B) :
    ∑ t ∈ range g.R, (g.pool y t).eval (g.incur w) ≤ g.R * B + g.n * g.M := by
  let cost t u := ∑ i, (g.profile y t u i).eval fun c => g.q t i c * w i c
  have total : ∑ t ∈ range g.R, (fair g.Block).eval (cost t) =
      (fair g.Block).eval (fun u => (fair g.Sample).eval (fun s => g.bill (y (u, s)) w)) := by
    simp only [cost, bill, FMeasure.eval_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
    conv => rhs; rw [fair_perm g.Block (Equiv.addRight (Fintype.equivFin g.I i))]
    rfl
  simp_rw [eval_pool]
  refine (sum_le_sum fun t ht =>
    (fair g.Block).mono fun u => g.incur_le _ t hw (small t (mem_range.mp ht) u)).trans ?_
  simp only [FMeasure.eval_add, FProb.eval_const, sum_add_distrib, sum_const, card_range,
    nsmul_eq_mul]
  rw [total, mul_left_comm (g.R : ℝ), mul_div_cancel₀ _ g.Rpos.ne']
  exact add_le_add (eval_le _ fun u => eval_le _ fun s => hb (u, s)) le_rfl

private def keys (y : g.Panel) (t : ℕ) (i : g.I) : Finset g.C :=
  univ.biUnion fun v => (y v t i).supp

private theorem keys_pool (y : g.Panel) t :
    ∀ a ∈ (g.pool y t).supp, ∀ i, a i ∈ g.keys y t i := by
  refine on_supp _ fun f hf => ?_
  rw [eval_pool, ← (fair g.Block).eval_zero]
  refine (fair g.Block).congr fun u _ => ?_
  rw [← (joint (g.profile y t u)).eval_zero]
  refine (joint (g.profile y t u)).congr fun a ha => hf a fun i => ?_
  refine on_supp _ (p := fun c => c ∈ g.keys y t i) ?_ _ (supported (g.profile y t u) i a ha)
  intro q hq
  change (fair g.Sample).eval (fun s => (y (g.blockAt u i, s) t i).eval q) = 0
  rw [← (fair g.Sample).eval_zero]
  exact (fair g.Sample).congr fun s _ =>
    ((y (g.blockAt u i, s) t i).congr (fun c hc =>
      hq c (mem_biUnion.mpr ⟨_, mem_univ _, hc⟩))).trans (FMeasure.eval_zero _)

private theorem card_keys {B N} {y : g.Panel} (h : ∀ v, g.Cert B N (y v)) {t} (ht : t < g.R) :
    ∑ i, (g.keys y t i).card ≤ g.n * (g.n * g.R ^ 3 * N) := by
  refine (sum_le_card_nsmul _ _ (g.n * g.R ^ 3 * N) fun i _ => ?_).trans (by simp [n])
  rw [← card_position, ← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun v _ => (h v).1 _ ht i)

def rowWidth (d H : ℕ) := d + g.n * (g.n * g.R ^ 3 * g.tapeWidth d H) + 1

def docketWidth (d H : ℕ) := g.n * g.R ^ 3 * g.tapeWidth d H + g.R * g.rowWidth d H

theorem present {B H} (can : g.Can B H) (F : ℕ → K → g.Row → ℝ)
    : ∃ D : ℕ → g.Plan,
      (∀ t, t < g.R → (D t).supp.card ≤ g.rowWidth (Fintype.card K) H)
        ∧ (∀ t, t < g.R → ∀ k, (D t).eval (F t k) = (g.dense t).eval (F t k))
        ∧ ∃ d : Finset g.Row,
          d.card ≤ g.docketWidth (Fintype.card K) H
            ∧ ∀ w,
              g.Box w → (∀ a ∈ d, g.Claim w a)
                → (1 + g.e) * ∑ t ∈ range g.R, (D t).eval (g.rival w) ≤ g.R * B + g.n * g.M := by
  obtain ⟨y, c, test⟩ := g.panel can F
  choose d sd low using fun v => (c v).2
  choose D size f e using fun t => g.scatter (F t) _ _ (g.keys_pool y t)
  have width t (ht : t < g.R) : (D t).supp.card ≤ g.rowWidth (Fintype.card K) H := by
    refine (size t).trans ?_
    unfold rowWidth
    gcongr
    exact g.card_keys c ht
  refine ⟨
    D,
    width,
    fun t ht k => (f t k).trans (by rw [eval_pool]; simp [(fun u => (test t ht u).1 k)]),
    univ.biUnion d ∪ (range g.R).biUnion (fun t => (D t).supp),
    ?_,
    ?_
  ⟩
  · refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
    · rw [← card_position, ← card_univ]
      exact card_biUnion_le_card_mul _ _ _ (fun v _ => sd v)
    · simpa using card_biUnion_le_card_mul _ _ _ (fun t ht => width t (mem_range.mp ht))
  intro w hw hd
  refine le_trans ?_
    (g.exposure y (fun t ht u => (test t ht u).2) hw (fun v =>
      low v w hw fun a ha => hd a (mem_union_left _ (mem_biUnion.mpr ⟨v, mem_univ _, ha⟩))))
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [← e, ← FMeasure.eval_mul]
  exact (D t).mono_on fun a ha => hd a (mem_union_right _ (mem_biUnion.mpr ⟨t, ht, ha⟩))
