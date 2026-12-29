/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Width on triples

As referenced in the proof of Lemma 4.3, use coordinate restriction
with a Behrend set. Standard triangle construction; compare mathlib
`Combinatorics.Extremal.RuzsaSzemeredi`. Thus we don't need
degeneration for this (compare OAI/LinearAlgebra/SpectralBooks/
TriangleSemiperimeter for its formalism, Tensor.Price.Width over ℂ).
-/

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

namespace Triple

lemma pull {n : ℕ} {s : Finset ℕ}
    (hn : s ⊆ Finset.range n) (free : ThreeAPFree (s : Set ℕ))
    (a : Fin 3 → S) :
    let W := Fin (3*n)
    ((Raw.edge K (a 0) (a 1) W).obj * (Raw.edge K (a 1) (a 2) W).obj *
      (Raw.edge K (a 2) (a 0) W).obj).Res
      (Raw.label K a (Fin n × s)).obj := by
  intro W
  rw [← Raw.prod_obj, ← Raw.prod_obj, Obj.res_obj]
  let V := Fin n × s
  have short (i : V) : i.2.val < n := Finset.mem_range.mp (hn i.2.property)
  let b (i : V) : W := ⟨i.1, by omega⟩
  let c (i : V) : W := ⟨i.1.val + i.2.val, by have := short i; omega⟩
  let d (i : V) : W := ⟨i.1.val + 2*i.2.val, by have := short i; omega⟩
  let u := ((Raw.edge K (a 0) (a 1) W).prod (Raw.edge K (a 1) (a 2) W)).prod
    (Raw.edge K (a 2) (a 0) W)
  change u.lay.Res u.val (Layout.shared a V) (shared _ _ _)
  let f (x : Fin 3 → V) : u.X := (((b (x 0),b (x 1)),(c (x 1),c (x 2))),d (x 2),d (x 0))
  have valid (x : Fin 3 → V) :
      (b (x 0) = b (x 1) ∧ c (x 1) = c (x 2) ∧ d (x 2) = d (x 0)) ↔
      ∀ i j, x i = x j := by
    refine ⟨?_,fun h => ⟨congrArg _ (h ..), congrArg _ (h ..), congrArg _ (h ..)⟩⟩
    simp only [b, c, d, W, Fin.mk.injEq]
    rintro ⟨e₀, e₁, e₂⟩
    -- Eliminating the starting points leaves a progression of steps in s.
    have progression : (x 1).2.val + (x 2).2.val = (x 0).2.val + (x 0).2.val := by
      omega
    have step := free (x 1).2.property (x 0).2.property (x 2).2.property progression
    have h10 : x 1 = x 0 := Prod.ext (Fin.ext e₀.symm) (Subtype.ext step)
    have h20 : x 2 = x 0 := Prod.ext (Fin.ext (by omega)) (Subtype.ext (by omega))
    have constant : ∀ i, x i = x 0 := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_two]
      exact ⟨rfl, h10, h20⟩
    exact fun i j => (constant i).trans (constant j).symm
  have eq : shared (Fin 3) V K = fun x => u.val (f x) := by
    funext x
    change _ = wire W K (b (x 0),b (x 1)) * wire W K (c (x 1),c (x 2)) *
      wire W K (d (x 2),d (x 0))
    simp only [wire, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc, valid, shared]
    congr 1
  rw [eq]
  refine Layout.res_pull _ (fun _ _ _ h => ?_)
  exact ⟨⟨⟨fun e => congrArg b (h 0 e), fun e => congrArg b (h 1 e)⟩,
    fun e => congrArg c (h 1 e), fun e => congrArg c (h 2 e)⟩,
    fun e => congrArg d (h 2 e), fun e => congrArg d (h 0 e)⟩

open Real Filter

-- For t = √(log n), the gain after the Behrend loss factors as ((2w - D)t - 4w)t.
-- Both factors tend to infinity, so their product eventually exceeds the fixed cost.
private lemma exists_scale {w D : ℝ} (gap : D < 2 * w) :
    ∃ n : ℕ, 0 < n ∧ D * log 3 + 4 * w * √(log n) < (2 * w - D) * log n := by
  have root : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have linear : Tendsto (fun n : ℕ => (2 * w - D) * √(log n) - 4 * w) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (root.const_mul_atTop (sub_pos.mpr gap))
  have gain : ∀ᶠ n : ℕ in atTop, D * log 3 < ((2 * w - D) * √(log n) - 4 * w) * √(log n) :=
    (linear.atTop_mul_atTop₀ root).eventually_gt_atTop _
  obtain ⟨n, hn, large⟩ := ((eventually_gt_atTop 0).and gain).exists
  refine ⟨n, hn, ?_⟩
  rwa [sub_mul, mul_assoc, mul_self_sqrt (log_natCast_nonneg n), lt_sub_iff_add_lt] at large

public lemma tri (p : LabelPrice K S) (a : Fin 3 → S) :
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0) := by
  let D := p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)
  let w := p.width a
  by_contra! gap
  obtain ⟨n, hn', gain⟩ := exists_scale (w := w) (D := D) gap
  obtain ⟨s, hs, card, free⟩ := rothNumberNat_spec n
  have large : (n : ℝ) * exp (-4 * √(log n)) ≤ s.card := card ▸ Behrend.roth_lower_bound
  have spos : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) large
  have logS := log_le_log (by positivity) large
  have : NeZero n := ⟨hn'.ne'⟩
  have : Nonempty (s : Type) := (Finset.card_pos.mp (by exact_mod_cast spos)).to_subtype
  have h : w * bits (Fin n × s) ≤ D * bits (Fin (3*n)) := by
    rw [show w = p.width a from rfl, ← LabelPrice.label]
    refine (p.res (Triple.pull hs free a)).trans ((p.mul_le ..).trans
      ((add_le_add (p.mul_le ..) le_rfl).trans ?_))
    rw [LabelPrice.edge, LabelPrice.edge, LabelPrice.edge, ← add_mul, ← add_mul]
  simp only [bits_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_mul, Nat.cast_ofNat, Real.logb, ← mul_div_assoc] at h
  rw [div_le_div_iff_of_pos_right (log_pos (by norm_num)),
    log_mul (by positivity) spos.ne', log_mul (by norm_num) (by positivity)] at h
  rw [log_mul (by positivity) (by positivity), log_exp] at logS
  linarith only [gain, h, mul_le_mul_of_nonneg_left logS (show 0 ≤ w from p.width_nonneg _)]

end Triple

end OAI.NumberTheory.Transcendence.TensorRate
