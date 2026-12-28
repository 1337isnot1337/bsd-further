/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Amortize
import Mathlib.Order.Zorn

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c

lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]

/-- A compatible preorder extending the order from the join operation, with bottom 1. -/
structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x

/-- A tropical price. -/
structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)

def IsPowerUnit (R : A → A → Prop) (u : A) : Prop := ∀ x, ∃ n : ℕ, R x (u ^ n)

/-- Catalytic preorder. -/
private def catalytic (R : A → A → Prop) (x y : A) : Prop := ∃ c, R (x * c) (y * c)

variable {R : A → A → Prop} {u x y z a b : A}

namespace Compatible
variable (hR : Compatible R)
include hR

lemma refl (x) : R x x := hR.of_le le_rfl

lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  simpa only [mul_comm z] using hR.mul_right z h

lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)

lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)

lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using hR.refl 1
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h

lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]; exact hR.le_mul_right _ _

private lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  refine ⟨k, fun n => hR.trans (hR.le_mul_right _ c) (hR.trans ?_ (hR.mul_left _ hk))⟩
  induction n with
  | zero => simpa using hR.refl c
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]; exact hR.mul_left _ hc

end Compatible

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma one : v 1 = 0 := by simpa using (hv.mul 1 1).symm

lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x := hv.one ▸ hv.mono (hR.one_le x)

lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih]; push_cast; ring

private lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩

end IsPrice

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

private structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y

private structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x

/-- Allow both a common catalyst and a power of the comparison `a ≤ b`.
For `a = b = 1` this is exactly the catalytic preorder. -/
private def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, catalytic R (x * b ^ n) (y * (a ⊔ b) ^ n)

private lemma Compatible.imposed [SupDistrib A] (hR : Compatible R) (a b) :
    CancelOrder (impose R a b) where
  of_le h := ⟨0, 1, by simpa using hR.of_le h⟩
  one_le x := ⟨0, 1, by simpa using hR.one_le x⟩
  cancel := by
    rintro x y e ⟨n, c, h⟩
    refine ⟨n, e * c, ?_⟩
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  mul_right z h := by
    obtain ⟨n, c, h⟩ := h
    refine ⟨n, c, ?_⟩
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hR.mul_right z h
  trans h g := by
    obtain ⟨n, c, h⟩ := h
    obtain ⟨m, d, g⟩ := g
    refine ⟨n + m, c * d, ?_⟩
    have f := hR.mul_right (b ^ m * d) h
    have k := hR.mul_right ((a ⊔ b) ^ n * c) g
    simp only [pow_add, mul_assoc, mul_left_comm, mul_comm] at f k ⊢
    exact hR.trans f k
  sup_le h g := by
    obtain ⟨n, c, h⟩ := h
    obtain ⟨m, d, g⟩ := g
    have mono (n : ℕ) (c : A) :=
      hR.mul_right c (hR.pow n (hR.of_le (show b ≤ a ⊔ b from le_sup_right)))
    refine ⟨n + m, c * d, ?_⟩
    rw [SupDistrib.sup_mul, SupDistrib.sup_mul]
    apply hR.sup_le
    · simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using hR.mul h (mono m d)
    · simpa only [pow_add, mul_assoc, mul_left_comm, mul_comm] using hR.mul g (mono n c)

/-- If a comparison follows from imposing in either direction, it already holds. -/
private lemma CancelOrder.of_both [SupDistrib A] (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, _, h⟩ := h
  obtain ⟨m, _, g⟩ := g
  have hn := hR.cancel h
  have hm := hR.cancel g
  clear h g
  rw [sup_comm] at hm
  -- Cancel one join. Its two terms each use one fewer factor from one witness.
  induction n generalizing x y m with
  | zero => simpa using hn
  | succ n ih =>
    induction m generalizing x y with
    | zero => simpa using hm
    | succ m jh =>
      refine hR.cancel (c := a ⊔ b) ?_
      rw [SupDistrib.mul_sup]
      apply hR.sup_le
      · apply jh
        · rw [mul_right_comm, mul_right_comm y]
          exact hR.mul hn (hR.of_le le_sup_left)
        · rwa [pow_succ', pow_succ' (a ⊔ b), ← mul_assoc, ← mul_assoc] at hm
      · apply ih (m := m + 1)
        · rwa [pow_succ', pow_succ' (a ⊔ b), ← mul_assoc, ← mul_assoc] at hn
        · rw [mul_right_comm, mul_right_comm y]
          exact hR.mul hm (hR.of_le le_sup_right)

private lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop}
    (hd : ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
      ∀ S, Compatible S → (S x y ∨ S a b) → S p q)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (fun c hc hchain t ht => by
    have hdir := hchain.directedOn
    refine ⟨fun x y => ∃ s ∈ c, s x y, ⟨{
      of_le := fun h => ⟨t, ht, (hc ht).1.of_le h⟩
      one_le := fun x => ⟨t, ht, (hc ht).1.one_le x⟩
      cancel := fun ⟨s, hsc, h⟩ => ⟨s, hsc, (hc hsc).1.cancel h⟩
      mul_right := fun z ⟨s, hsc, h⟩ => ⟨s, hsc, (hc hsc).1.mul_right z h⟩
      trans := fun ⟨s, hsc, h⟩ ⟨s', hsc', g⟩ =>
        let ⟨r, hrc, hsr, hsr'⟩ := hdir s hsc s' hsc'
        ⟨r, hrc, (hc hrc).1.trans (hsr _ _ h) (hsr' _ _ g)⟩
      sup_le := fun ⟨s, hsc, h⟩ ⟨s', hsc', g⟩ =>
        let ⟨r, hrc, hsr, hsr'⟩ := hdir s hsc s' hsc'
        ⟨r, hrc, (hc hrc).1.sup_le (hsr _ _ h) (hsr' _ _ g)⟩ },
      fun _ _ h ⟨s, hsc, g⟩ => (hc hsc).2 _ _ h g⟩, fun s h _ _ p => ⟨s, h, p⟩⟩)
    (impose R 1 1) ⟨hR.imposed 1 1, by
      rintro x y h ⟨n, g⟩
      exact ha x y h (by simpa using g)⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    have hself : impose S a b a b := ⟨1, 1, by
      rw [pow_one, pow_one, mul_one, mul_one, mul_comm]
      exact hS.mul_left _ (hS.of_le le_sup_left)⟩
    exact hn (hmax ⟨hS.imposed a b, h⟩ (fun _ _ g => ⟨0, 1, by simpa⟩) _ _ hself)
  refine ⟨S, ⟨hS, fun a b => ?_⟩, fun _ _ g => hRS _ _ ⟨0, 1, by simpa using g⟩, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨_, _, r, hu⟩ := hd p q
  exact hs _ _ r (hS.of_both
    (hu _ (hS.imposed a b).toCompatible (.inl f))
    (hu _ (hS.imposed b a).toCompatible (.inr g)))

/-! ### Normalization in a total preorder -/

namespace TotalOrder

private lemma bracket (hR : TotalOrder R) (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero => exact ⟨0, by simpa using hR.one_le x, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih => exact (hR.total x (u ^ k)).elim ih fun h => ⟨k, h, hk⟩

/-- Two quantities agree if their multiples lie in a common interval of fixed width
for each positive integer multiplier. -/
private lemma eq_of_brackets {p q : ℝ} (width : ℝ)
    (h : ∀ n : ℕ, 0 < n → ∃ l : ℝ, n * p ∈ Set.Icc l (l + width) ∧
      n * q ∈ Set.Icc l (l + width)) : p = q := by
  apply le_antisymm
  · refine le_of_amortized width fun n hn => ?_
    obtain ⟨_, hp, hq⟩ := h n hn
    exact hp.2.trans (add_le_add_left hq.1 _)
  · refine le_of_amortized width fun n hn => ?_
    obtain ⟨_, hp, hq⟩ := h n hn
    exact hq.2.trans (add_le_add_left hp.1 _)

/-- Take the supremum of the assigned lower prices per copy. Powers of the unit
give upper bounds and place each product estimate in an interval of width `d + d`. -/
private lemma price (hR : TotalOrder R) (hu : IsPowerUnit R u)
    {L : A → ℝ → Prop} {d : ℝ} (unit : ∀ m : ℕ, L (u ^ m) (m * d))
    (pow : ∀ {a p}, L a p → ∀ n : ℕ, L (a ^ n) (n * p))
    (bound : ∀ {a p} (m : ℕ), L a p → R a (u ^ m) → p ≤ m * d) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → p ≤ v x) ∧
      ∀ x q, (∀ (n : ℕ) a p, L a p → R a (x ^ n) → p ≤ n * q) → v x ≤ q := by
  let slopes (x : A) := {r : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ a p, L a p ∧ R a (x ^ n) ∧ r = p / n}
  let v (x : A) := sSup (slopes x)
  have nonempty (x) : (slopes x).Nonempty :=
    ⟨_, 1, Nat.one_pos, _, _, unit 0, by simpa using hR.one_le x, rfl⟩
  have upper {x} {n m : ℕ} (hn : 0 < n) (h : R (x ^ n) (u ^ m)) :
      m * d / n ∈ upperBounds (slopes x) := by
    rintro _ ⟨k, hk, a, p, ha, hx, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn)).mpr ?_
    rw [mul_comm p, mul_right_comm (m : ℝ), ← Nat.cast_mul]
    apply bound (m * k) (pow ha n)
    rw [pow_mul]
    refine hR.trans (hR.pow n hx) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  have bounded (x) : BddAbove (slopes x) := by
    obtain ⟨m, hm⟩ := hu (x ^ 1)
    exact ⟨_, upper Nat.one_pos hm⟩
  have lower {x} {n m : ℕ} (hn : 0 < n) (h : R (u ^ m) (x ^ n)) :
      m * d ≤ n * v x :=
    (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp
      (le_csSup (bounded x) ⟨n, hn, _, _, unit m, h, rfl⟩)
  have above {x} {n m : ℕ} (hn : 0 < n) (h : R (x ^ n) (u ^ m)) :
      n * v x ≤ m * d :=
    (le_div_iff₀' (Nat.cast_pos.mpr hn)).mp (csSup_le (nonempty x) (upper hn h))
  have mono {x y} (h : R x y) : v x ≤ v y := by
    apply csSup_le_csSup (bounded y) (nonempty x)
    rintro _ ⟨n, hn, a, p, ha, hx, rfl⟩
    exact ⟨n, hn, a, p, ha, hR.trans hx (hR.pow n h), rfl⟩
  refine ⟨v, ⟨mono, fun x y => ?_, fun x y => ?_⟩, ?_, ?_⟩
  · refine eq_of_brackets (d + d) fun n hn => ?_
    obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
    obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
    have hl := hR.mul hil hjl
    have hr := hR.mul hir hjr
    rw [← mul_pow, ← pow_add] at hl hr
    refine ⟨i * d + j * d, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Nat.cast_add, add_mul] using lower hn hl
    · simpa only [add_add_add_comm i, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        using above hn hr
    · rw [mul_add]
      refine ⟨add_le_add (lower hn hil) (lower hn hjl), ?_⟩
      rw [add_add_add_comm]
      simpa only [Nat.cast_succ, add_mul, one_mul] using add_le_add (above hn hir) (above hn hjr)
  · refine le_antisymm ?_ (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    exact (hR.total x y).elim
      (fun h => le_max_of_le_right (mono (hR.sup_le h (hR.refl _))))
      (fun h => le_max_of_le_left (mono (hR.sup_le (hR.refl _) h)))
  · intro x p hx
    exact le_csSup (bounded x) ⟨1, Nat.one_pos, x, p, hx,
      by simpa using hR.refl x, by simp⟩
  · intro x q h
    apply csSup_le (nonempty x)
    rintro _ ⟨n, hn, a, p, ha, hx, rfl⟩
    exact (div_le_iff₀' (Nat.cast_pos.mpr hn)).mpr (h n a p ha hx)

private lemma normalize (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1) :
    ∃ v, IsPrice R v ∧ v u = 1 := by
  let L (a : A) (p : ℝ) := ∃ i : ℕ, a = u ^ i ∧ p = i
  have unit (i : ℕ) : L (u ^ i) (i * (1 : ℝ)) := ⟨i, rfl, mul_one _⟩
  have powers {a p} (h : L a p) (n : ℕ) : L (a ^ n) (n * p) := by
    obtain ⟨i, rfl, rfl⟩ := h
    exact ⟨i * n, (pow_mul ..).symm, by rw [Nat.cast_mul, mul_comm]⟩
  have bound {a p} (m : ℕ) (h : L a p) (ha : R a (u ^ m)) : p ≤ m * (1 : ℝ) := by
    obtain ⟨i, rfl, rfl⟩ := h
    rw [mul_one, Nat.cast_le]
    by_contra! hmi
    have g := hR.trans (hR.pow_mono u (show m + 1 ≤ i from hmi)) ha
    exact hn (hR.cancel (c := u ^ m) (by rwa [one_mul, ← pow_succ']))
  obtain ⟨v, hv, hl, hr⟩ := hR.price hu unit powers bound
  refine ⟨v, hv, le_antisymm (hr u 1 fun n _ _ => bound n) ?_⟩
  simpa using hl _ _ (unit 1)

end TotalOrder

/-! ### Comparison -/

/-- Tropical comparison principle. -/
theorem Compatible.iterates
    [SupDistrib A]
    (hR : Compatible R) (hu : IsPowerUnit R u) (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ)
    : ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  have hcat : catalytic R (x ^ (m * 2)) (y ^ (m * 2) * u) := by
    by_contra hn
    obtain ⟨S, hs, hRS, hbad⟩ :=
      hR.exists_total
        (bad := fun a b => a = x ^ (m * 2) ∧ b = y ^ (m * 2) * u)
        (by
          rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩)
        (by rintro _ _ ⟨rfl, rfl⟩; exact hn)
    have hns : ¬ S u 1 := fun he => by
      obtain ⟨k, hk⟩ := hu (x ^ (m * 2))
      have g := hs.pow k he
      rw [one_pow] at g
      exact hbad _ _ ⟨rfl, rfl⟩ (hs.trans (hRS _ _ hk) (hs.trans g (hs.one_le _)))
    obtain ⟨v, hv, hvu⟩ := hs.normalize (fun w => (hu w).imp fun _ => hRS _ _) hns
    have hle := hv.mono ((hs.total _ _).resolve_left (hbad _ _ ⟨rfl, rfl⟩))
    rw [hv.mul, hvu, hv.pow, hv.pow] at hle
    exact not_lt_of_ge hle
      (lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left (h v (hv.weaken hRS)) (Nat.cast_nonneg _))
        zero_lt_one)
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hcat
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-! ### Price extension -/

/-- Multiplicative closure conditions on assignments `L` and upper bounds `U`. -/
structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)

def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q

variable {L U : A → ℝ → Prop} {c p : ℝ}

private lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact hC.mul ih h

private lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) :
    U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.upper hC.one
  | succ n ih => rw [pow_succ]; push_cast; rw [add_mul, one_mul]; exact hC.mul_upper ih h

/-- Tropical price extension principle. -/
theorem Compatible.extend
    [SupDistrib A]
    (hR : Compatible R) (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U)
    (h : Consistent R L U)
    : ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨
      fun _ => 0,
      ⟨fun _ => le_rfl, fun _ _ => (add_zero _).symm, fun _ _ => (max_self _).symm⟩,
      fun _ _ hx => le_antisymm (hn (hC.upper hx)) (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩),
      fun _ _ => hn
    ⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, hall⟩ :=
    hR.exists_total
      (bad := fun x y => ∃ p q, L x p ∧ U y q ∧ q < p)
      (by
        rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
        refine ⟨
          x * a,
          y * a ⊔ x * b,
          ⟨
            _,
            _,
            hC.mul hx ha,
            hC.sup (hC.mul_upper hy (hC.upper ha)) (hC.mul_upper (hC.upper hx) hb),
            max_lt (by gcongr) (by gcongr)
          ⟩,
          fun S hS g =>
            g.elim
              (fun g => hS.trans (hS.mul_right _ g) (hS.of_le le_sup_left))
              (fun g => hS.trans (hS.mul_left _ g) (hS.of_le le_sup_right))
        ⟩)
      (by
        rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
        obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
        exact not_le_of_gt hqp
          (le_of_amortized (k * c) fun n _ =>
            h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)))
  have g : Consistent S L U := fun _ _ _ _ hx hy hxy =>
    le_of_not_gt fun hlt => hall _ _ ⟨_, _, hx, hy, hlt⟩ hxy
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv :=
      (hs.total u (w ^ k)).resolve_right fun huv =>
        not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    exact fun x =>
      let ⟨n, hn⟩ := hu x
      ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  obtain ⟨v, hv, lower, upper⟩ :=
    hs.price hwu (hC.pow hw) hC.pow (fun m ha => g ha (hC.upper (hC.pow hw m)))
  have ub (x p) (hx : U x p) : v x ≤ p :=
    upper x p fun n _ _ ha => g ha (hC.pow_upper hx n)
  exact ⟨v, hv.weaken hRS, fun x p hx =>
    le_antisymm (ub x p (hC.upper hx)) (lower x p hx), ub⟩

/-! ### Special cases of extension -/

/--
If `f` preserves product, 1 and join, and reflects preorder, prices extend along `f`,
provided the image contains an order unit.
-/
theorem Compatible.extend_image
    {B : Type*} [CommMonoid B] [SemilatticeSup B]
    {S : B → B → Prop} {v : B → ℝ} [SupDistrib A]
    (hR : Compatible R) (hv : IsPrice S v)
    (f : B →* A) (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u))
    : ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := fun ⟨b, hb, hvb⟩ ⟨c, hc, hvc⟩ =>
    ⟨b * c, by rw [map_mul, hb, hc], by rw [hv.mul, hvb, hvc]⟩
  have hc : Constraints L L := ⟨
    ⟨1, map_one _, hv.one⟩,
    id,
    hm,
    hm,
    by rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩; exact ⟨b ⊔ c, hf .., hv.sup ..⟩
  ⟩
  obtain ⟨w, hw, he, _⟩ :=
    hR.extend hu ⟨u, rfl, rfl⟩ hc
      (by rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g; exact hv.mono (href b c g))
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
