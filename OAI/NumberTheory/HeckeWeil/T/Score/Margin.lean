/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Score.Power
public import OAI.NumberTheory.HeckeWeil.T.Core.Marginal

/-!
# Negligible fold loss on marginal partitions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft soft_cover_iff)
open Filter
open scoped Classical

/-- Soft-max error budget. -/
def Light (I : Type*) [Fintype I] (w : ℝ) (d : ℝ) : Prop := w * Real.log (Fintype.card I) ≤ d

lemma Light.bound {I : Type*} [Fintype I] {w d : ℝ} (h : Light I w d) (hw : 0 ≤ w)
    {f : I → WithBot ℝ} {c} (hf : ∀ i, f i ≤ c) :
    soft w f ≤ c + ↑d :=
  (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw hf).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr h))

lemma le_of_thin {x y : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    n • x ≤ n • y + ↑(n * ε)) : x ≤ y :=
  le_of_dilute fun ε he => ((eventually_gt_atTop 0).and (h ε he)).exists

section
variable {S X : Type} {V : View S X} {n : ℕ}

lemma marginal_light [Finite X] (V : View S X) {w ε : ℝ} (hw : 0 ≤ w) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Light (Marginal V n) w (n * ε) := by
  filter_upwards [slowCounts X w he] with n hn
  exact (mul_le_mul_of_nonneg_left (Marginal.log_le V n) hw).trans hn

/-- Marginal cuts give soft covers with arbitrarily small cost per copy. -/
lemma marginal_cover [Finite X] (V : View S X) {w : ℝ} (hw : 0 ≤ w) {x y : WithBot ℝ}
    (h : ∀ n : ℕ, 0 < n → ∃ F : Marginal V n → WithBot ℝ,
      n • x ≤ soft w F ∧ ∀ m, F m ≤ n • y) : x ≤ y :=
  (soft_cover_iff (Marginal V) hw).mp
    (fun _ he => ((eventually_gt_atTop 0).and (marginal_light V hw he)).exists) x y h

/-- Choose one degree at which both marginal costs fit their half of the budget.
Separate infimum-zero conditions would not ensure a common degree. -/
lemma marginal_pair_cover {R Y : Type} [Finite X] [Finite Y] (V : View S X) (W : View R Y)
    {w : ℝ} (hw : 0 ≤ w) {x y : WithBot ℝ}
    (h : ∀ n : ℕ, 0 < n → ∃ F : Marginal V n × Marginal W n → WithBot ℝ,
      n • x ≤ soft w F ∧ ∀ m, F m ≤ n • y) : x ≤ y := by
  refine (soft_cover_iff (fun n => Marginal V n × Marginal W n) hw).mp ?_ x y h
  intro ε he
  obtain ⟨n, hn, hv, hw'⟩ := ((eventually_gt_atTop 0).and
    ((marginal_light V hw (half_pos he)).and (marginal_light W hw (half_pos he)))).exists
  refine ⟨n, hn, ?_⟩
  rcases isEmpty_or_nonempty (Marginal V n × Marginal W n) with hempty | ⟨⟨p, q⟩⟩
  · rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]
    positivity
  have : Nonempty (Marginal V n) := ⟨p⟩
  have : Nonempty (Marginal W n) := ⟨q⟩
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]
  exact (add_le_add hv hw').trans_eq (by rw [← mul_add, add_halves])

/-- Marginal score. -/
def Marginal.mark (m : Marginal V n) (s : X → ℝ) := tsumScore s n m.rep

lemma Marginal.on {m : Marginal V n} {s} (hs : V.Score s) {x} (hx : x ∈ m.cell) :
    tsumScore s n x = m.mark s :=
  (m.same hx).score hs

variable {K : Type} [Field K]

lemma Marginal.mono (m : Marginal V n) {s} (hs : V.Score s) (T : (Fin n → X) → K) :
    Mono (tsumScore s n) (m.cell.indicator T) (m.mark s) :=
  mono_indicator.mpr fun _ hx _ => Marginal.on hs hx

/-- Sector of tensor power at a given marginal. -/
def Marginal.cut (m : Marginal V n) (T : X → K) := m.cell.indicator (tpow T n)

lemma sum_cut [Finite X] (V : View S X) (T : X → K) :
    ∑ m : Marginal V n, m.cut T = tpow T n :=
  sum_bucket (marginal V) _
end

lemma finite_cover {S : Type} [Nonempty S] {u : Set S} (h : u.Finite) :
    ∃ r : Finset S, r.Nonempty ∧ u ⊆ r :=
  ⟨insert Classical.ofNonempty h.toFinset, Finset.insert_nonempty .., by simp⟩

variable
  {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}
variable {T : X → K} {n : ℕ}
variable {u : Finset E} {w : ℝ}

lemma cut_le (hn : 0 < n) (hs : V.Score s) (m : Marginal V n) (T : X → K) :
    P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s) ≤ n • P.score V s T :=
  P.sector hn m.box (m.mono hs _)

/-- The cuts may come from any view that defines the score. Only the view
used for pricing needs the support bound. -/
lemma cut_soft {S : Type} {W : View S X} (h : Fold P.book u w) (hv : V.supp ⊆ u)
    (hn : 0 < n) (hs : W.Score s) (T : X → K) :
    n • P.score V s T ≤ soft w (fun m : Marginal W n =>
      P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s)) := by
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  rw [← sum_cut W]
  exact P.sc_cover h ((V.supp_pow n).trans hv) _ _ (fun m => m.mono hs _)

/-- Test an upper bound on the marginal cuts of a view defining the score.
The logarithmic cost of combining the cuts vanishes per copy. -/
lemma le_of_cuts {S : Type} {W : View S X} (hs : W.Score s) {r}
    (h : ∀ n : ℕ, 0 < n → ∀ m : Marginal W n,
      P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s) ≤ n • r) :
    P.score V s T ≤ r := by
  obtain ⟨u, hu, hv⟩ := finite_cover V.fin
  have fold := P.fold hu
  refine marginal_cover W fold.nonneg fun n hn => ?_
  exact ⟨_, P.cut_soft fold hv hn hs T, h n hn⟩

lemma sc_shift_le (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    {c : ℝ} (h : ∀ x, T x ≠ 0 → s x ≤ t x + c) :
    P.score V s T ≤ P.score V t T + ↑c := by
  refine P.le_of_cuts hs fun n hn m => ?_
  by_cases z : m.cut T = 0
  · simp [z, P.rules.vval_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp z
  rw [nsmul_add]
  refine le_trans ?_ (add_le_add (P.cut_le hn ht m T) le_rfl)
  rw [add_assoc, ← WithBot.coe_nsmul, ← WithBot.coe_add]
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  rw [← m.mono hs _ x hx, ← m.mono ht _ x hx]
  have hz : tpow T n x ≠ 0 := fun e =>
    hx (by simp only [Marginal.cut, Set.indicator, e, ite_self, Pi.zero_apply])
  simpa [tsumScore, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (tpi_ne.mp hz i))

lemma sc_shift (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    {c : ℝ} (h : ∀ x, T x ≠ 0 → s x = t x + c) :
    P.score V s T = P.score V t T + ↑c := by
  refine le_antisymm (P.sc_shift_le hs ht _ fun x hx => (h x hx).le) ?_
  refine (add_le_add (P.sc_shift_le ht hs _ (c := -c) fun x hx => by simp [h x hx]) le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add]; simp

lemma sc_order (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    (h : ∀ x, T x ≠ 0 → s x ≤ t x) :
    P.score V s T ≤ P.score V t T := by
  simpa using P.sc_shift_le hs ht T (c := 0) (by simpa)

lemma sc_face (hs : V.Score s) {w} (hw : V.Score w) (nn : ∀ x, T x ≠ 0 → 0 ≤ w x)
    {U : X → K} (hf : ∀ x, U x = if w x = 0 then T x else 0) :
    P.score V s U ≤ P.score V s T := by
  refine P.le_of_cuts hs fun n hn m => ?_
  have e : m.cut U = if m.mark w = 0 then m.cut T else 0 := by
    ext x
    have e : tpow U n x = if ∀ i, w (x i) = 0 then tpow T n x else 0 := by
      simp [hf, Finset.prod_ite_zero]
    simp only [Marginal.cut, Set.indicator,
      apply_ite (fun f : (Fin n → X) → K => f x), Pi.zero_apply, e]
    by_cases hx : x ∈ m.cell
    · rw [ite_eq_left hx, ite_eq_left hx, ← Marginal.on hw hx]
      by_cases hz : tpow T n x = 0
      · rw [hz]; simp
      · simp only [tsumScore, Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => nn _ (tpi_ne.mp hz i)), Finset.mem_univ, true_implies]
    · rw [ite_eq_right hx, ite_eq_right hx]; simp
  rw [e]
  split
  · exact P.cut_le hn hs m T
  · simp [P.rules.vval_zero]

end Price

end OAI.NumberTheory.HeckeWeil.T
