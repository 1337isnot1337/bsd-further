/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

variable {K S : Type} [Field K]

/-- For distinct prices that agree on a positive base, compare two powers.
The gain is nonpositive at `p` and exceeds the given bound at `q`. -/
private lemma separate {p q : Price K S} (base : Menu K S)
    (same : q.pay base = p.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) (a : ℝ) :
    ∃ x y : Menu K S, p.pay y ≤ p.pay x ∧ a < q.pay y - q.pay x := by
  obtain ⟨z, hz⟩ := not_forall.mp (mt Price.ext_pay ne)
  -- Allow one base payment for rounding the reference price of z ^ n.
  obtain ⟨n, gap⟩ := exists_lt_nsmul (abs_pos.mpr (sub_ne_zero.mpr hz)) (a + p.pay base)
  have large : a + p.pay base < |p.pay (z ^ n) - q.pay (z ^ n)| := by
    simpa only [Price.pay_pow, ← mul_sub, abs_mul, Nat.abs_cast, nsmul_eq_mul] using gap
  let t := p.pay (z ^ n) / p.pay base
  have ht : 0 ≤ t := div_nonneg (p.pay_nonneg _) pos.le
  have lo := (le_div_iff₀ pos).mp (Nat.floor_le ht)
  have hi := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one t)
  rcases lt_abs.mp large with below | above
  · refine ⟨z ^ n, base ^ ⌊t⌋₊, ?_, ?_⟩
    · rw [p.pay_pow base]
      exact lo
    · rw [q.pay_pow base, same]
      linarith only [hi, below]
  · refine ⟨base ^ (⌊t⌋₊ + 1), z ^ n, ?_, ?_⟩
    · rw [p.pay_pow base, Nat.cast_add, Nat.cast_one]
      exact hi.le
    · rw [q.pay_pow base, same, Nat.cast_add, Nat.cast_one]
      linarith only [lo, above]

theorem penalty
    (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)}
    (compact : IsCompact R) (norm : ∀ q ∈ R, q.pay base = p.pay base) (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f)
    : ∃ x y : Menu K S,
      p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y)
        ∧ ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on
    (p := fun s =>
      ∃ x y : Menu K S,
        p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧ ∀ q ∈ s, f q ≤ q.pay y - q.pay x)
    ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x, y, h, g, k⟩
    exact ⟨x, y, h, g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x, y, h, g, k⟩ ⟨x', y', h', g', k'⟩
    refine ⟨x * x', y * y', by simp [h, h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨x, y, h, gap⟩ :=
      separate base (norm q hq) pos (ne_of_mem_of_not_mem hq away).symm (f q)
    -- Taking the supremum keeps the gain nonnegative at every price.
    have loc : f q < q.pay (x ⊔ y) - q.pay x :=
      gap.trans_le (sub_le_sub (q.pay_mono le_sup_right) le_rfl)
    have opn := isOpen_lt cont ((Price.pay_continuous (x ⊔ y)).sub (Price.pay_continuous x))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (opn.mem_nhds loc), x, x ⊔ y, ?_,
      fun r => r.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    rw [p.pay_sup, max_eq_left h]

variable [Finite S]

private def ruler : Menu K S := Menu.single (Raw.label K id (Fin 2)).obj (Raw.label_ne _ _ _)

private lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _

private lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _

/--
Inner/outer alternative on a boundary price, in terms of
three menu resources (demand, credit, yield).
-/
def BoundaryBound (U : Set (Price K S)) (γ R : ℝ) (D C Y : Menu K S) (q : Price K S) : Prop :=
  (∃ (t : ℝ) (ht : 0 < t),
      q.scale t ht.le ∈ U ∧ t * q.pay D ≤ t * q.pay C + (γ - 1)
        ∧ t * q.pay C + (γ - 10) ≤ t * q.pay Y)
    ∨ (q.pay D ≤ q.pay C ∧ q.pay C + R * q.width id ≤ q.pay Y)

namespace BoundaryBound

variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}

lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      ext
      simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]

lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      ext x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (p.cost r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))

end BoundaryBound

private lemma compact_slice (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Price.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (p.d_width id a b).trans (le_of_eq hp))

omit [Finite S] in
private lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩

theorem coupons
    (p : Price K S)
    {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ)
    (R : ℝ)
    : ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (p.d_width id a b)
  obtain ⟨d, c, y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have near_mem : near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp near_mem
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R * q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x, z, eq, mono, big⟩ :=
    penalty p ruler (by rwa [ruler_pay]) ((compact_slice (p.width id)).diff opn)
      (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1)
      (fun h => h.2 pin)
      cont
  refine ⟨d * x * x, c * x * z, y * z * z, ?_, BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul, eq]
    linarith only [gap]
  · by_cases h : q ∈ N
    · obtain ⟨mem, low, high⟩ := sub h
      left
      have e : q.scale 1 zero_le_one = q := by ext; simp
      refine ⟨1, zero_lt_one, by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul, one_mul]
        linarith only [low, mono q]
      · simp only [q.pay_mul, one_mul]
        linarith only [high, mono q]
    · obtain ⟨low, high⟩ := max_le_iff.mp (big q ⟨norm, h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low], by linarith only [high]⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
