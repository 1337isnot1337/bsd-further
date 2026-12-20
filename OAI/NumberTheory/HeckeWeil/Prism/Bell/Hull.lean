/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Root
import OAI.NumberTheory.HeckeWeil.Prism.PL.Match

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable {P : Price Site T}
variable {A : Type} [CommRing A] [Algebra K A]

lemma Moves.between {f : ℝ → Feat A} (h : Moves f) {w : Bell P A}
    (h0 : bell P (f 0) ≤ w) (h1 : bell P (f 1) ≤ w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    bell P (f t) ≤ w := by
  apply le_def.mpr; intro L
  have m : Moves (fun u => L.onF (f u)) := (Moves.const L).both h _
  have k := m.chord P 0 1 ht
  rw [mul_zero, zero_add, mul_one] at k
  refine k.trans ?_
  have ha : 0 ≤ ((1 - t : ℝ) : EReal) := EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2)
  have hb : 0 ≤ (t : EReal) := EReal.coe_nonneg.mpr ht.1
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_def.mp h0 L) ha)
    (mul_le_mul_of_nonneg_left (le_def.mp h1 L) hb)).trans ?_
  rw [← EReal.right_distrib_of_nonneg ha hb, ← EReal.coe_add, sub_add_cancel,
    EReal.coe_one, one_mul]

namespace Bell

lemma Has.convex {w : Bell P A} {x} {a b}
    (ha : w.Has x a) (hb : w.Has x b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    w.Has x (s • a + t • b) := by
  obtain rfl : s = 1 - t := by linarith
  cases w; rename_i F
  apply Has.of_tap
  rw [Prism.tap, ← bell_mul]
  refine ((Moves.const F).mul (Moves.tapping x (Rides.segment a b))).between
    ?_ ?_ ⟨ht, sub_nonneg.mp hs⟩
  · simpa [bell_mul, Prism.tap] using ha.tap
  · simpa [bell_mul, Prism.tap] using hb.tap

local notation "PairS" => Pair Site

variable {w : Bell P A} {x : A}

lemma has_hull {s : Finset PairS} (h : ∀ a ∈ s, w.Has x a)
    {a : PairS} (ha : a ∈ convexHull ℝ (s : Set PairS)) : w.Has x a :=
  convexHull_min (t := {b | w.Has x b}) (fun _ hb => h _ hb)
    (fun _ ha _ hb _ _ => Has.convex ha hb) ha

/-- Taps at the given placements supply every tap below their envelope. -/
lemma has_of_le_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (b : ι → PairS)
    (h : ∀ i, w.Has x (b i)) {a : PairS}
    (ha : a.pl ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => (b i).pl)) :
    w.Has x a := by
  classical
  have le : a.pl ≤ (Finset.univ.image b).sup' (Finset.univ_nonempty.image b) Pair.pl := by
    rw [Finset.sup'_image]
    exact ha
  obtain ⟨p, hp, e, hle⟩ := Pair.dominated_of_le _ le
  refine (has_hull (w := w) (x := x) ?_ hp).lower e.symm hle
  intro q hq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact h i

end Bell

end OAI.NumberTheory.HeckeWeil.Prism
