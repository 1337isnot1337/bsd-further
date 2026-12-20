/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coupling motions

An abstract bootstrapping lemma used to prove simultaneous convexity of price.
For a family of cost landscapes (functions of the placements of the moving legs),
we postulate the *splitting property* (`Splits`). In one leg, with endpoints
`a` and `b`, we can pass to a new landscape `g`; it is bounded above in two ways:
by the old landscape, and by “pulling” the leg to an endpoint and paying a
fraction of a shift `c` (if endpoint `b`) or `-c` (if endpoint `a`). Either
endpoint alone suffices; the shift can be prescribed, the endpoint need not be.
Importantly, `g` is as favorable as the old landscape (up to arbitrarily small
loss) at a prescribed target point.

Fix one leg and apply induction to the rest. Start with the shift for which pulling
toward the second endpoint gives the desired bound. Raise it in steps of ε.
Pulling toward the first endpoint costs at most ε once the shift reaches
the opposite corner difference. Pulling toward the second bounds that
corner of the new landscape by the previous step's threshold.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open Function
open scoped Classical

variable {S M : Type} {d : S → S → ℝ} {a b x : S} {t : ℝ}

@[expose] public section

/-- Between-ness at fraction `t`. -/
def Between (d : S → S → ℝ) (a b x : S) (t : ℝ) :=
  d a x = t * d a b ∧ d x b = (1 - t) * d a b

/-- Upper bounds on the branch pulling leg `i` to `b` with shift `c`. -/
def Pull (d : S → S → ℝ) (i : M) (a b : S) (c : ℝ) (f g : (M → S) → ℝ) :=
  ∀ z t, t ∈ Set.Icc (0 : ℝ) 1 → Between d a b (z i) t →
    g z ≤ f z ∧ g z ≤ f (update z i b) + (1 - t) * c

/-- Can split any leg, prescribing the shift and (up to ε) preserving the
price at the target placement. -/
def Splits (d : S → S → ℝ) (F : ((M → S) → ℝ) → Prop) :=
  ∀ ⦃f⦄, F f → ∀ (i : M) (a b : S) (z : M → S) (c : ℝ) ⦃ε : ℝ⦄, 0 < ε →
    ∃ g, F g ∧ f z ≤ g z + ε ∧ (Pull d i a b c f g ∨ Pull d i b a (-c) f g)

end

lemma Between.swap (dsymm : ∀ x y, d x y = d y x) (h : Between d a b x t) :
    Between d b a x (1 - t) := by
  rw [Between, dsymm b x, dsymm x a, dsymm b a, sub_sub_cancel]
  exact ⟨h.2, h.1⟩

variable {F : ((M → S) → ℝ) → Prop} {f : (M → S) → ℝ}
variable (splitter : Splits d F) (dself : ∀ x, d x x = 0) (dsymm : ∀ x y, d x y = d y x)

include splitter dself dsymm

/-- Joint convexity along simultaneous motion of any finite set of legs. -/
public theorem Splits.joint (s : Finset M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q z : M → S}
    (hz : ∀ i, Between d (p i) (q i) (z i) t)
    (hstatic : ∀ i ∉ s, p i = z i ∧ q i = z i)
    (hf : F f) :
    f z ≤ (1 - t) * f p + t * f q := by
  induction s using Finset.induction_on generalizing p q z f with
  | empty =>
    have hp : p = z := funext fun i => (hstatic i (by simp)).1
    have hq : q = z := funext fun i => (hstatic i (by simp)).2
    rw [hp, hq]
    exact le_of_eq (by ring)
  | @insert i s _ ih =>
    have rest {g} (hg : F g) (a : S) :
        g (update z i a) ≤ (1 - t) * g (update p i a) + t * g (update q i a) := by
      refine ih ?_ ?_ hg
      · intro j
        by_cases h : j = i
        · simp [Between, h, dself]
        · simpa only [update_of_ne h] using hz j
      · intro j hj
        by_cases h : j = i
        · simp [h]
        · simpa only [update_of_ne h] using hstatic j (by simp [h, hj])
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let c (n : ℕ) := f p - f (update p i (q i)) + n * ε
    obtain ⟨n, hn⟩ := exists_nat_gt ((f (update q i (p i)) - f q - c 0) / ε)
    replace hn : f (update q i (p i)) ≤ f q + c n := by
      unfold c at *
      push_cast at *
      linarith only [(div_lt_iff₀ hε).mp hn]
    suffices ∀ {g}, F g → g p ≤ f p → g q ≤ f q → g (update p i (q i)) ≤ f (update p i (q i)) →
        g (update q i (p i)) ≤ f q + c n → g z ≤ (1 - t) * f p + t * f q + ε from
      this hf le_rfl le_rfl le_rfl hn
    clear hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g hg hp hq hp' hq'
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨u, hu, h, h₁|h₂⟩ := splitter hg i (p i) (q i) z (c (n - 1)) hδ
      · cases n with
        | zero =>
          have hr := rest hg (q i)
          rw [update_eq_self] at hr
          have hb := (h₁ z t ht (hz i)).2
          simp [c] at hb
          linarith only [h, hb, hr, hε, mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr ht.2),
            mul_le_mul_of_nonneg_left hq ht.1]
        | succ n =>
          have left {x} (hx : x i = p i) := h₁ x 0 (Set.left_mem_Icc.mpr zero_le_one)
            (by simp [Between, hx, dself])
          have right {x} (hx : x i = q i) := (h₁ x 1 (Set.right_mem_Icc.mpr zero_le_one)
            (by simp [Between, hx, dself])).1
          have hq'' := (left (update_self i (p i) q)).2
          simp only [update_idem, update_eq_self, sub_zero, one_mul, Nat.succ_sub_one] at hq''
          exact h.trans (add_le_add_left (ih n (Nat.lt_succ_self n) hu
            ((left rfl).1.trans hp) ((right rfl).trans hq)
            ((right (update_self ..)).trans hp') (hq''.trans (add_le_add_left hq _))) _)
      · have hr := rest hg (p i)
        rw [update_eq_self] at hr
        have hb := (h₂ z (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ ((hz i).swap dsymm)).2
        have hc : c n ≤ c (n - 1) + ε := by
          cases n <;> simp [c, add_mul, add_assoc, hε.le]
        linarith only [h, hb, hr, mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left (hq'.trans (add_le_add_right hc _)) ht.1,
          mul_le_mul_of_nonneg_right ht.2 hε.le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
