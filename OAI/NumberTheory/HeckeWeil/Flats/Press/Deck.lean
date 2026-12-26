/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Walsh

/-! A short deck of mixers by sampling independently.

For a uniform mixer, every nontrivial Walsh character has nonpositive
mean on the image of each nonzero packet vector. A shear gives the needed
symmetry. Exponential moments then factor over the whole deck.
-/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Mix

open Walsh Real

variable {n h k l : ℕ}

/--
Penalty at level `u` on a Walsh character: size of packet if character trivial on packet
subspace, else zero.
-/
def loss (m : Mix n h k l) (u : ℕ) (w : Lane n l) : ℝ := ∑ i ∈ packet u 0, ch w (m.get (0, i))

/-- Total penalty on character. -/
def total (m : Mix n h k l) (w : Lane n l) : ℝ := ∑ u ∈ range (k + 1), m.loss u w

variable (m : Mix n h k l)

lemma loss_nn (u) (w) : 0 ≤ m.loss u w :=
  ch_positive _ (by intro y hy x; simp [top_add, mem_packet.mp hy]) _ (by
    intro x y
    rw [← ch_add, ← map_add]; simp)

lemma total_nn (w) : 0 ≤ m.total w := sum_nonneg fun u _ => m.loss_nn u w

/-- The geometric sum of packet sizes bounds the total penalty. -/
lemma total_le (w) : m.total w ≤ 2 * 2 ^ k - 1 := by
  calc
    _ ≤ ∑ u ∈ range (k + 1), (2 : ℝ) ^ u := by
      refine sum_le_sum fun u hu => ?_
      apply (sum_le_sum (s := packet u (0 : Vec k)) fun i _ => ch_le w (m.get (0, i))).trans
      simp [card_zero_packet (Nat.lt_succ_iff.mp (mem_range.mp hu))]
    _ ≤ _ := by
      have h := geom_sum_mul (2 : ℝ) (k + 1)
      rw [pow_succ] at h
      linarith

private abbrev L (h l k : ℕ) := Lane h l × Vec k

variable (i : Fin k)

/-- For nonzero frequency, sum of character over candidate images is nonpositive (complement
of a subspace). -/
private lemma half {w : Lane n l} (hw : w ≠ 0) :
    ∑ b : L h l k with b.2 i ≠ 0, ch w (m.get b) ≤ 0 := by
  have eq : ∑ b, ch w (m.get b) = 0 :=
    (Equiv.sum_comp m.get.toEquiv (ch w)).trans (ch_vanish hw)
  have hp : 0 ≤ ∑ b : L h l k with b.2 i = 0, ch w (m.get b) :=
    ch_positive _ (by intro b hb x; simp [(mem_filter.mp hb).2]) _ (by simp [ch_add])
  exact (le_add_of_nonneg_left hp).trans ((sum_filter_add_sum_filter_not _ _ _).trans eq).le

private instance : Fintype (Mix n h k l) := Fintype.ofInjective (fun m => ⇑m.get) (by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e
  have : a = b := AddEquiv.ext (congrFun e)
  subst b
  rfl)

/-- Fix a bit where `x` is one. A shear sends `(0, x)` to any vector
with that bit set and fixes the stripe pointwise. Precomposition thus
permutes all mixers, so the average is constant on this half-space. -/
private lemma avg_ch {w : Lane n l} (hw : w ≠ 0) {x : Vec k} (hx : x ≠ 0) :
    ∑ m : Mix n h k l, ch w (m.get (0, x)) ≤ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let S : Finset (L h l k) := {b | b.2 i ≠ 0}
  have same (b) (hb : b ∈ S) :
      ∑ m : Mix n h k l, ch w (m.get (0, x)) = ∑ m : Mix n h k l, ch w (m.get b) := by
    let a : L h l k := b - (0, x)
    have ha : a.2 i = 0 := by
      simp [a, (bit_cases _).resolve_left hi, (bit_cases _).resolve_left (mem_filter.mp hb).2]
    let T (y : L h l k) := y + y.2 i • a
    have sq : Function.Involutive T := by
      intro y
      simp [T, ha, add_assoc, ← add_smul, CharTwo.add_self_eq_zero]
    let e : L h l k ≃+ L h l k :=
      { sq.toPerm T with
        map_add' y z := by
          change T (y + z) = T y + T z
          simp [T, add_smul, add_add_add_comm] }
    let move (m : Mix n h k l) : Mix n h k l :=
      ⟨e.trans m.get, by
        intro s
        change m.get (T ((0, s), 0)) = _
        simp [T, m.stripe]⟩
    have inv : Function.Involutive move := by
      rintro ⟨f, hf⟩
      dsimp only [move]
      congr 1
      exact AddEquiv.ext fun y => congrArg f (sq y)
    symm
    refine Fintype.sum_equiv (inv.toPerm _) _ _ fun m => ?_
    change _ = ch w (m.get (T (0, x)))
    simp [T, a, (bit_cases _).resolve_left hi]
  by_contra! pos
  have h := sum_pos (s := S) (fun b hb => (same b hb).symm ▸ pos) ⟨(0, x), by simp [S, hi]⟩
  rw [sum_comm] at h
  exact h.not_ge (sum_nonpos fun m _ => m.half i hw)

/-- Only the zero vector in each packet costs a positive amount on average. -/
private lemma avg_total {w : Lane n l} (hw : w ≠ 0) :
    ∑ m : Mix n h k l, m.total w ≤ Fintype.card (Mix n h k l) * (k + 1 : ℝ) := by
  unfold total loss
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ range (k + 1), (Fintype.card (Mix n h k l) : ℝ) := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_comm]
      have zero : (0 : Vec k) ∈ packet u 0 := by simp
      apply (sum_le_sum_of_subset_of_nonpos (singleton_subset_iff.mpr zero)
        (fun x _ hx => avg_ch hw (by simpa using hx))).trans
      simp [show ((0, 0) : L h l k) = 0 from rfl]
    _ = _ := by simp [mul_comm]

/-- Apply `exp t ≤ 1 + 2t` on `[0, 1]` to the scaled penalty. -/
private lemma moment {w : Lane n l} (hw : w ≠ 0) :
    ∑ m : Mix n h k l, exp (m.total w / (2 * 2 ^ k)) ≤
      Fintype.card (Mix n h k l) * exp ((k + 1 : ℝ) / 2 ^ k) := by
  have step (m : Mix n h k l) :
      exp (m.total w / (2 * 2 ^ k)) ≤ m.total w / 2 ^ k + 1 := by
    have nn := abs_of_nonneg (div_nonneg (m.total_nn w) (by positivity : (0 : ℝ) ≤ 2 * 2 ^ k))
    have hi := (m.total_le w).trans (sub_le_self _ zero_le_one)
    have q := abs_exp_sub_one_le (nn.trans_le ((div_le_one (by positivity)).mpr hi))
    rw [nn, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at q
    linarith [(abs_le.mp q).2]
  apply (sum_le_sum fun m _ => step m).trans
  rw [sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _))
  rw [mul_add, mul_one, ← mul_div_assoc]
  gcongr
  exact avg_total hw

/-- The smallest positive deck size strictly exceeding `(n + l) 2^k / (k + 1)`.
This pays for all `2^(n+l) - 1` nonzero frequencies in the moment bound. -/
def rounds (n k l : ℕ) : ℕ := (n + l) * 2 ^ k / (k + 1) + 1

instance : NeZero (rounds n k l) := ⟨by unfold rounds; positivity⟩

/-- Sum the exponential moment over all decks and nonzero frequencies.
Independence gives a product, so some deck works simultaneously. -/
theorem short_deck (he : n = h + k)
    : ∃ d : Fin (rounds n k l) → Mix n h k l, ∀ w ≠ 0,
      ∑ i, (d i).total w ≤ rounds n k l * (4 * (k + 1 : ℝ)) := by
  have : Nonempty (Mix n h k l) := nonempty he
  let N := rounds n k l
  let S := (univ : Finset (Lane n l)).erase 0
  let p (w) (d : Fin N → Mix n h k l) := exp ((∑ i, (d i).total w) / (2 * 2 ^ k))
  let C := exp (N * ((k + 1 : ℝ) / 2 ^ k))
  have single (w) (hw : w ∈ S) :
      ∑ d, p w d ≤ ∑ _ : Fin N → Mix n h k l, C := by
    simp only [p, sum_div, Real.exp_sum]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (m : Mix n h k l) =>
      exp (m.total w / (2 * 2 ^ k)))]
    simpa [C, Real.exp_nat_mul, mul_pow] using
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le)
        (moment (h := h) (k := k) (mem_erase.mp hw).1) N)
  have aux : ∑ d, ∑ w ∈ S, p w d ≤ ∑ _ : Fin N → Mix n h k l, S.card * C := by
    rw [sum_comm]
    apply (sum_le_sum single).trans
    rw [sum_comm]
    simp
  obtain ⟨d, -, hd⟩ := exists_le_of_sum_le univ_nonempty aux
  refine ⟨d, fun w hw => ?_⟩
  have bound : (S.card : ℝ) ≤ exp (n + l : ℝ) := by
    have card : (S.card : ℝ) ≤ 2 ^ (n + l) := by
      exact_mod_cast (card_le_univ S).trans (le_of_eq (by simp [Lane, pow_add]))
    apply card.trans
    rw [← Nat.cast_add, ← mul_one ((n + l : ℕ) : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have le := (single_le_sum (fun _ _ => (exp_pos _).le) (mem_erase.mpr ⟨hw, mem_univ _⟩)).trans hd
  have h := le.trans (mul_le_mul_of_nonneg_right bound (show 0 ≤ C from (exp_pos _).le))
  simp only [C, ← exp_add, exp_le_exp] at h
  have size : (n + l : ℝ) * 2 ^ k ≤ N * (k + 1 : ℝ) := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp
      (Nat.lt_succ_self ((n + l) * 2 ^ k / (k + 1)))).le
  field_simp at h
  change _ ≤ (N : ℝ) * _
  linarith only [h, size]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Mix
