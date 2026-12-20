/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Expand

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Matching packets up to scalars with a given squared cost -/

open OAI.NumberTheory.HeckeWeil.AR Finset

variable {F : Frame} {W : Web F} [Lat W] {A : F}

/-- Match with zero drift modulo scalars. -/
def Match (p q : Packet W) (r : ℝ) : Prop :=
  ∃ (A : F) (x y : W A), packet x = p ∧ packet y = q ∧
    dist (dev x) (dev y) ^ 2 ≤ r ∧ drift (dev x) (dev y) = 0

namespace Match
variable {p q u v : Packet W} {r s : ℝ}

lemma symm (h : Match p q r) : Match q p r := by
  obtain ⟨_, x, y, rfl, rfl, h, h'⟩ := h
  exact ⟨_, y, x, rfl, rfl, by rwa [dist_comm], by rwa [drift_comm]⟩

lemma refl (p : Packet W) : Match p p 0 := by
  cases p with
  | packet A x => exact ⟨A, x, x, rfl, rfl, by simp⟩

lemma realize {x : W A} (h : Match (packet x) q r) :
    ∃ (y : W A) (t : ℝ), packet y = q ∧ dist x (shift y t) ^ 2 ≤ r := by
  obtain ⟨_, z, y, e, rfl, h, -⟩ := h
  obtain ⟨g, rfl⟩ := packet_eq.mp e
  refine ⟨g ▷ᵍ y, -len y + len z, packet_act .., ?_⟩
  rw [← Lat.act_shift, Web.dist_act, ← dist_shift _ _ (-len z), shift_shift,
    add_assoc, add_neg_cancel, add_zero]
  exact h

lemma add (h : Match p q r) (k : Match u v s) : Match (p + u) (q + v) (r + s) := by
  obtain ⟨_, x, y, rfl, rfl, h, h'⟩ := h
  obtain ⟨_, z, w, rfl, rfl, k, k'⟩ := k
  refine ⟨_, x ⊗ᵍ z, y ⊗ᵍ w, rfl, rfl, ?_⟩
  rw [dev_ten, dev_ten]
  have d := le_antisymm
    ((drift_ten_le (dev x) (dev y) (dev z) (dev w)).trans (by rw [h', k', add_zero]))
    (drift_nonneg ..)
  refine ⟨?_, d⟩
  have e := drift_sq_ten (dev x) (dev y) (dev z) (dev w)
  rw [d, h', k', coupling] at e
  linarith

lemma nsmul (h : Match p q r) (n : ℕ) : Match (n • p) (n • q) (n * r) := by
  induction n with
  | zero => rw [zero_smul, zero_smul, Nat.cast_zero, zero_mul]; exact .refl _
  | succ n ih => rw [succ_nsmul, succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact ih.add h

lemma cross (h : Match p q r) (n k : ℕ) :
    Match (n • p + k • q) (k • p + n • q) (|↑n - (k : ℝ)| * r) := by
  wlog e : k ≤ n generalizing k n
  · rw [abs_sub_comm]
    exact (this k n (le_of_not_ge e)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.cast_add, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d), add_smul, add_smul,
    add_right_comm, ← add_assoc (k • p) (k • q)]
  simpa using (Match.refl (k • p + k • q)).add (h.nsmul d)

lemma sum {ι : Type*} (s : Finset ι) {a b : ι → Packet W} {e : ι → ℝ}
    (h : ∀ i, Match (a i) (b i) (e i)) :
    Match (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Match.refl (0 : Packet W))
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (h i).add ih

/-- Coupling two multisets, padded crosswise. -/
lemma counts {ι : Type*} [Fintype ι] (x : ι → W A) (hx : ∀ i, Center (dev (x i))) (k l : ι → ℕ) :
    Match ((∑ i, k i • packet (x i)) + (∑ i, l i) • packet (W.o A))
      ((∑ i, l i • packet (x i)) + (∑ i, k i) • packet (W.o A))
      (∑ i, |↑(k i) - (l i : ℝ)| * size (dev (x i)) ^ 2) := by
  rw [sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
  exact Match.sum _ fun i => Match.cross
    ⟨_, x i, 0, rfl, rfl, by simp [size, (hx i).drift_zero]⟩ _ _

/-- Compare a random word with the corresponding deterministic counts,
allowing zero copies and scalar corrections. -/
lemma stack_words [Copies F] [Blocks W] (I : Slots) (x : I → W A)
    (hc : ∀ i, Center (dev (x i))) (n : ℕ) :
    let N := n * Fintype.card I
    ∃ (D : F) (y : W (powReg (F.copy I ▣ A) N ▣ D)) (J : Slots) (t : J → ℝ),
      packet y = packet (stack J (fun j => (anchor (t j) : W F.unit))) +
        (n • (∑ i, packet (x i)) + packet (W.o (powReg A N))) ∧
      dist (powPt (stack I x) N ⊗ᵍ W.o D) y ^ 2 ≤ √N * ∑ i, size (dev (x i)) ^ 2 := by
  intro N
  obtain ⟨J, B, C, y, k, e, ey, tot, var⟩ := expand_packet I x N
  let z := powPt (W.o A) N
  -- Match across deterministic and empirical counts, with extra zero copies z.
  have m (j : J) :
      Match (packet (y j ⊗ᵍ z)) (n • (∑ i, packet (x i)) + packet z)
        (∑ i, |↑(k j i) - (n : ℝ)| * size (G.dev (x i)) ^ 2) := by
    have sumN : (∑ _ : I, n) = N := by simp [N, Nat.mul_comm]
    rw [packet_ten, ey, packet_powPt, smul_sum]
    simpa only [sumN, tot] using Match.counts x hc (k j) (fun _ => n)
  choose w t ew dw using fun j => (m j).realize
  have hz : z = 0 := zero_powPt N
  let D := C ▣ powReg A N
  have pkt : packet (stack J (fun j => y j ⊗ᵍ z)) =
      packet (powPt (stack I x) N ⊗ᵍ W.o D) := by
    have hd : W.o D = W.o C ⊗ᵍ z := by rw [hz, Web.ten_zero]
    rw [packet_stack_ten, e, hd, packet_ten, packet_powPt (stack I x), packet_ten, add_assoc]
  obtain ⟨g, hg⟩ := packet_eq.mp pkt
  refine ⟨D, g ▷ᵍ stack J (fun j => shift (w j) (t j)), J, t, ?_, ?_⟩
  · rw [packet_act, packet_shift_stack _ w ew, hz]
  · rw [← hg, Web.dist_act, dist_sq_stack]
    refine (expect_le_expect (fun j _ => dw j)).trans ?_
    rw [expect_sum_comm, mul_sum]
    have rat : (N : ℝ) / Fintype.card I = n := by
      unfold N
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    rw [rat] at var
    refine sum_le_sum fun i _ => ?_
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (expect_abs_le_sqrt (var i)) (sq_nonneg _)

end OAI.NumberTheory.HeckeWeil.G.Match
