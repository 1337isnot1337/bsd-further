/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Analysis.Normed.Affine.AddTorsor

public import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize

/-! # Kirszbraun extension for finite wire metrics

For one new site, allow a common error r ≥ 0 in the squared distance
bounds at a variable Euclidean position x. Minimize dist x z ^ 2 + r
for the prescribed position z. Move x and the new metric point the same
fraction towards any old site. CAT(0) comparison gives a new common error.
If the distance to that site exceeds its bound at z, a short move strictly
decreases the objective. Thus the minimizing metric already works at z.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set AffineMap

variable {F : Family}
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dist_move (x y z : E) {t : ℝ} (ht : 0 ≤ t)
    : dist (lineMap x y t) z ^ 2
      = (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  rw [dist_comm, dist_comm x z, dist_comm y z, dist_comm x y]
  simp only [dist_eq_norm]
  rw [show z - lineMap x y t = z - x - t • (y - x) by simp [lineMap_apply]; abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht, show z - y = z - x - (y - x) by abel]
  rw [norm_sub_sq_real (x := z - x)]
  ring

section Insert

def feasible (F : Family) (d : Distance I) (p : I → E) (x : E) (r : ℝ)
    (e : Distance (Option I)) : Prop :=
  F.good e ∧ e.pull some = d ∧ 0 ≤ r ∧ ∀ a, e none (some a) ^ 2 ≤ dist x (p a) ^ 2 + r

variable {d : Distance I} {p : I → E}

theorem feasible.compact [FiniteDimensional ℝ E] (z : E) (R : ℝ)
    : IsCompact {P : E × ℝ × Distance (Option I) |
        dist P.1 z ^ 2 + P.2.1 ≤ R ∧ feasible F d p P.1 P.2.1 P.2.2} := by
  -- Bound all distances through the added site.
  let radius : Option I → ℝ := Option.elim' 0 fun a =>
    Real.sqrt ((Real.sqrt R + dist z (p a)) ^ 2 + R)
  let b : Distance (Option I) := fun i j => radius i + radius j
  let := FiniteDimensional.proper_real E
  have box := (isCompact_closedBall z (Real.sqrt R)).prod
    ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := 0) (b := b)))
  apply box.of_isClosed_subset
  · have ce : Continuous (fun P : E × ℝ × Distance (Option I) => P.2.2) := by fun_prop
    refine (isClosed_le (by fun_prop) continuous_const).and
      (((F.closed _).preimage ce).and
        ((isClosed_eq ((Distance.continuous_pull _).comp ce) continuous_const).and
          ((isClosed_le continuous_const (by fun_prop)).and ?_)))
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop)
  · rintro ⟨x, r, e⟩ ⟨h, he, -, hr, hb⟩
    change dist x z ^ 2 + r ≤ R at h
    have hx := Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right hr).trans h)
    have hR := (le_add_of_nonneg_left (sq_nonneg _)).trans h
    have hl := F.laws he
    have bound : ∀ i, e none i ≤ radius i := by
      rintro (_ | a)
      · exact (hl.self _).le
      · apply Real.le_sqrt_of_sq_le
        have ha := (dist_triangle x z (p a)).trans (add_le_add hx le_rfl)
        exact (hb a).trans (add_le_add (pow_le_pow_left₀ dist_nonneg ha 2) hR)
    refine ⟨hx, ⟨hr, hR⟩, hl.nonneg, fun i j => ?_⟩
    apply (hl.triangle i none j).trans
    rw [hl.comm i none]
    exact add_le_add (bound i) (bound j)

/-- Move both points towards site a. The difference between the two
quadratic terms in the comparison formulas is independent of site b.
Adding it to the error cancels the quadratic term for the move towards a
in the Euclidean squared distance to z. -/
theorem feasible.move
    (hd : ∀ a b, d a b ^ 2 ≤ dist (p a) (p b) ^ 2)
    {x : E} {r : ℝ} {e : Distance (Option I)} (h : feasible F d p x r e)
    (a : I) (z : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ y s e', feasible F d p y s e' ∧
      dist y z ^ 2 + s = (1 - t) * (dist x z ^ 2 + r) +
        t * (dist (p a) z ^ 2 - (1 - t) * e none (some a) ^ 2) := by
  obtain ⟨e', he', he, hb⟩ := F.insert h.1 none (some a) _ ht
  let g : Option I → Option (Option I) := Option.map some
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  obtain ⟨-, hsome, hr, bound⟩ := h
  let s := (1 - t) * r + t * (1 - t) * (dist x (p a) ^ 2 - e none (some a) ^ 2)
  refine ⟨lineMap x (p a) t, s, e'.pull g, ⟨F.pull he' g, ?_, ?_, ?_⟩, ?_⟩
  · change (e'.pull some).pull some = d
    rw [he, hsome]
  · unfold s
    linear_combination t * (1 - t) * bound a + (1 - t) ^ 2 * hr
  · intro b
    have hc := F.cat he' ht hb (some (some b))
    simp only [Distance.of_pull_eq he, Distance.of_pull_eq hsome] at hc
    apply hc.trans
    rw [dist_move _ _ _ ht₀]
    unfold s
    linear_combination (1 - t) * bound b + t * hd a b
  · rw [dist_move _ _ _ ht₀]
    unfold s
    ring

theorem insert
    [FiniteDimensional ℝ E] (hc : F.good d) (hd : ∀ a b, d a b ≤ dist (p a) (p b)) (z : E)
    : ∃ e : Distance (Option I), F.good e ∧ e.pull some = d ∧
        ∀ a, e none (some a) ≤ dist z (p a) := by
  have hd₂ (a b : I) := pow_le_pow_left₀ ((F.laws hc).nonneg a b) (hd a b) 2
  let a₀ : I := Classical.ofNonempty
  let g : Option I → I := (·.getD a₀)
  have hf : feasible F d p (p a₀) 0 (d.pull g) := by
    refine ⟨F.pull hc g, rfl, le_rfl, fun b => ?_⟩
    rw [add_zero]
    exact hd₂ a₀ b
  obtain ⟨⟨x, r, e⟩, ⟨hx, h⟩, hmin⟩ :=
    (feasible.compact z (dist (p a₀) z ^ 2 + 0)).exists_isMinOn
      ⟨(p a₀, 0, _), le_rfl, hf⟩
      (f := fun P => dist P.1 z ^ 2 + P.2.1) (by fun_prop)
  change feasible F d p x r e at h
  refine ⟨e, h.1, h.2.1, fun a => ?_⟩
  rw [dist_comm z]
  apply le_of_sq_le_sq _ dist_nonneg
  by_contra! bad
  -- Choose t so the saving on this site exceeds the quadratic cost of moving.
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr bad) (e none (some a) ^ 2)
  have ht₁ : t < 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (e none (some a)))
    rw [mul_one]
    exact hsmall.trans_le (sub_le_self _ (sq_nonneg _))
  obtain ⟨y, s, e', he', cost⟩ := h.move hd₂ a z ⟨ht.le, ht₁.le⟩
  have improve : dist y z ^ 2 + s < dist x z ^ 2 + r := by
    rw [cost]
    linear_combination t * hsmall + t * sq_nonneg (dist x z) + t * h.2.2.1
  exact improve.not_ge (@hmin (y, s, e') ⟨improve.le.trans hx, he'⟩)

end Insert

variable [FiniteDimensional ℝ E]
open Function

public theorem extend
    (F : Family)
    (p : J → E)
    {I : Type} [Fintype I] [Nonempty I]
    {d : Distance I} (hc : F.good d)
    (f : I → J) (hf : Injective f) (hd : ∀ a b, d a b ≤ dist (p (f a)) (p (f b)))
    : ∃ e : Distance J, F.good e ∧ e.pull f = d ∧ ∀ a b, e a b ≤ dist (p a) (p b) := by
  by_cases hs : Surjective f
  · obtain ⟨g, hg⟩ := hs.hasRightInverse
    have hl := hg.leftInverse_of_injective hf
    refine ⟨d.pull g, F.pull hc g, ?_, ?_⟩
    · funext a b; simp [Distance.pull, hl a, hl b]
    · intro a b; simpa only [Distance.pull, hg a, hg b] using hd (g a) (g b)
  obtain ⟨y, hy⟩ := not_forall.mp hs
  let g : Option I → J := Option.elim' y f
  have hg : Injective g := Option.injective_iff.mpr ⟨hf, hy⟩
  obtain ⟨e, he, heq, hr⟩ := insert hc (p := p ∘ f) hd (p y)
  have hl := F.laws he
  have hd' : ∀ a b, e a b ≤ dist (p (g a)) (p (g b)) := by
    rintro (_ | a) (_ | b)
    · rw [hl.self]; exact dist_nonneg
    · exact hr _
    · rw [hl.comm, dist_comm]; exact hr _
    · rw [Distance.of_pull_eq heq]; exact hd _ _
  obtain ⟨e', he', he'e, hr'⟩ := extend F p he g hg hd'
  refine ⟨e', he', ?_, hr'⟩
  change (e'.pull g).pull some = _
  rw [he'e, heq]
termination_by Fintype.card J - Fintype.card I
decreasing_by
  have := Fintype.card_le_of_injective _ hg
  rw [Fintype.card_option] at this ⊢
  omega

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
