/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.ContextComparison
public import OAI.NumberTheory.Amortize
import OAI.NumberTheory.HeckeWeil.G.Separation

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

/-- The extra factor is carried through all copies. -/
lemma pow_catalyst (n : ℕ) (h : R (x * z) (y * z)) : R (x ^ n * z) (y ^ n * z) := by
  let S (a b : Additive A) (_ : ℕ) := R a.toMul b.toMul
  have copies := ContextComparison.nsmul S (fun a => hR.refl a.toMul)
    (fun p q => hR.trans p q) (x := .ofMul x) (y := .ofMul y) (c := .ofMul z)
    (r := 0) (fun w => hR.mul_right w.toMul h) n 0
  simp only [add_zero] at copies
  exact copies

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
  exact hR.pow_catalyst n hc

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

/-- If each side of a join gives the comparison after some power, cancel the join. -/
private lemma CancelOrder.of_both [SupDistrib A] (hR : CancelOrder R) {n m : ℕ}
    (hn : R (x * b ^ n) (y * (a ⊔ b) ^ n))
    (hm : R (x * a ^ m) (y * (a ⊔ b) ^ m)) : R x y := by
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

open Additive OAI.NumberTheory.HeckeWeil.G.Separation

/-- Choose a maximal multiplicative family of pairs `(c, d)` with `R c d` for which
`R (x * c) (y * d)` never holds for a forbidden comparison `(x, y)`.
The diagonal pairs give cancellation. Maximality forces totality. -/
private lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop}
    (hd : ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
      ∀ S, Compatible S → ∀ c d,
        (S (x * c) (y * d) ∨ S (a * c) (b * d)) → S (p * c) (q * d))
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let diagonal : AddSubmonoid (Additive A × Additive A) := {
    carrier := {t | t.1 = t.2}
    zero_mem' := rfl
    add_mem' := fun h k => congrArg₂ (· + ·) h k }
  let forbidden := {t : Additive A × Additive A | ¬ R t.1.toMul t.2.toMul ∨
    ∃ x y, bad x y ∧ R (x * t.1.toMul) (y * t.2.toMul)}
  have avoids : Avoids forbidden diagonal := by
    rintro ⟨c, d⟩ h
    change c = d at h
    subst d
    rintro (hn | ⟨x, y, h, g⟩)
    · exact hn (hR.refl _)
    · exact ha x y h ⟨_, g⟩
  obtain ⟨q, hdiag, hmax⟩ := extend avoids
  have ordered {c d} (ht : (ofMul c, ofMul d) ∈ q) : R c d :=
    of_not_not fun hn => hmax.1 _ ht (.inl hn)
  let S (x y : A) := ∃ c d, (ofMul c, ofMul d) ∈ q ∧ R (x * c) (y * d)
  have hRS : R ≤ S := fun _ _ h => ⟨1, 1, q.zero_mem, by simpa using h⟩
  have hS : CancelOrder S := {
    of_le := fun h => hRS _ _ (hR.of_le h)
    one_le := fun x => hRS _ _ (hR.one_le x)
    cancel := by
      rintro x y e ⟨c, d, ht, h⟩
      have he : (ofMul e, ofMul e) ∈ q := hdiag rfl
      rw [mul_assoc, mul_assoc] at h
      exact ⟨e * c, e * d, add_mem he ht, h⟩
    mul_right := by
      rintro x y z ⟨c, d, ht, h⟩
      refine ⟨c, d, ht, ?_⟩
      rw [mul_right_comm, mul_right_comm y]
      exact hR.mul_right z h
    trans := by
      rintro x y z ⟨c, d, ht, h⟩ ⟨e, f, hu, g⟩
      refine ⟨c * e, d * f, add_mem ht hu, ?_⟩
      have left := hR.mul_right e h
      have right := hR.mul_right d g
      simp only [mul_left_comm, mul_comm] at left right ⊢
      exact hR.trans left right
    sup_le := by
      rintro x y z ⟨c, d, ht, h⟩ ⟨e, f, hu, g⟩
      refine ⟨c * e, d * f, add_mem ht hu, ?_⟩
      rw [SupDistrib.sup_mul]
      apply hR.sup_le
      · simpa only [mul_assoc] using hR.mul h (ordered hu)
      · simpa only [mul_assoc, mul_left_comm, mul_comm] using hR.mul g (ordered ht) }
  -- Adjoining (b, a ⊔ b) would give S a b. A failed comparison thus has a power witness.
  have violation (a b) (hn : ¬ S a b) :
      ∃ x y, ∃ n : ℕ, bad x y ∧ S (x * b ^ n) (y * (a ⊔ b) ^ n) := by
    have outside : (ofMul b, ofMul (a ⊔ b)) ∉ q := by
      intro ht
      apply hn
      refine ⟨_, _, ht, ?_⟩
      rw [mul_comm]
      exact hR.mul_left _ (hR.of_le le_sup_left)
    obtain ⟨n, _, ⟨c, d⟩, ht, h⟩ := witness hmax outside
    rcases h with h | ⟨x, y, hxy, h⟩
    · have hb : R b (a ⊔ b) := hR.of_le le_sup_right
      have hcd : R c.toMul d.toMul := ordered ht
      exact (h (hR.mul (hR.pow n hb) hcd)).elim
    · refine ⟨x, y, n, hxy, c.toMul, d.toMul, ht, ?_⟩
      rw [mul_assoc, mul_assoc]
      exact h
  have safe : ∀ x y, bad x y → ¬ S x y :=
    fun x y h ⟨_, _, ht, g⟩ => hmax.1 _ ht (.inr ⟨x, y, h, g⟩)
  refine ⟨S, ⟨hS, fun a b => ?_⟩, hRS, safe⟩
  by_contra! h
  obtain ⟨_, _, n, hx, f⟩ := violation _ _ h.1
  obtain ⟨_, _, m, hz, g⟩ := violation _ _ h.2
  obtain ⟨_, _, hp, combine⟩ := hd hx hz
  rw [sup_comm] at g
  have both := combine S hS.toCompatible
  exact safe _ _ hp (hS.of_both (a := a) (b := b) (n := n) (m := m)
    (both _ _ (.inl f)) (both _ _ (.inr g)))

/-! ### Normalization in a total preorder -/

namespace TotalOrder

/-- Separate the upper bounds from all strict violations of lower bounds.
Maximality makes the cut downward closed in the object, and the power unit
ensures its additive price is finite. Totality then takes care of joins. -/
private lemma realize (hR : TotalOrder R) (hu : IsPowerUnit R u)
    {L U : AddSubmonoid (Additive A × ℝ)} {c : ℝ} (hc : (ofMul u, c) ∈ U) (sub : L ≤ U)
    (bound : ∀ ⦃x y⦄, x ∈ L → y ∈ U → R x.1.toMul y.1.toMul → x.2 ≤ y.2) :
    ∃ v, IsPrice R v ∧ (∀ x p, (ofMul x, p) ∈ L → v x = p) ∧
      (∀ x p, (ofMul x, p) ∈ U → v x ≤ p) := by
  let bad := {z : Additive A × ℝ | ∃ w ∈ L, R w.1.toMul z.1.toMul ∧ z.2 < w.2}
  have avoids : Avoids bad U := by
    rintro _ hy ⟨_, hx, h, lt⟩
    exact lt.not_ge (bound hx hy h)
  obtain ⟨q, hq, hmax⟩ := extend avoids
  have cut : Cut q := by
    refine ⟨fun hx => le_of_not_gt fun lt =>
      hmax.1 _ hx ⟨_, L.zero_mem, hR.one_le _, lt⟩, complement hmax ?_⟩
    rintro _ ⟨_, hx, h, hlt⟩ _ ⟨_, hy, k, klt⟩
    exact ⟨_, add_mem hx hy, hR.mul h k, add_lt_add hlt klt⟩
  have mono {x y} (h : R x y) : price q (ofMul x) ≤ price q (ofMul y) := by
    refine le_price fun a ha => cut.price_le ?_
    by_contra hn
    obtain ⟨n, _, z, hz, w, hw, le, lt⟩ := witness hmax hn
    exact hmax.1 _ (add_mem (nsmul_mem ha n) hz)
      ⟨w, hw, hR.trans le (hR.mul_right z.1.toMul (hR.pow n h)), lt⟩
  have finite (x) : price q (ofMul x) ≠ ⊤ := by
    obtain ⟨n, hn⟩ := hu x
    have huq : (ofMul u, c) ∈ q := hq hc
    have he := (mono hn).trans (cut.price_le (nsmul_mem huq n))
    exact ne_top_of_le_ne_top WithTop.coe_ne_top he
  choose v hv using fun x => WithTop.ne_top_iff_exists.mp (finite x)
  have mv {x y} (h : R x y) : v x ≤ v y := by
    apply WithTop.coe_le_coe.mp
    rw [hv, hv]
    exact mono h
  have ub (x p) (h : (ofMul x, p) ∈ U) : v x ≤ p :=
    WithTop.coe_le_coe.mp ((hv x).le.trans (cut.price_le (hq h)))
  refine ⟨v, ⟨mv, fun x y => ?_, fun x y => ?_⟩, fun x p h => (ub x p (sub h)).antisymm ?_, ub⟩
  · apply WithTop.coe_injective
    rw [WithTop.coe_add, hv, hv, hv]
    exact cut.price_add _ _
  · refine le_antisymm ?_ (max_le (mv (hR.of_le le_sup_left)) (mv (hR.of_le le_sup_right)))
    exact (hR.total x y).elim
      (fun h => le_max_of_le_right (mv (hR.sup_le h (hR.refl _))))
      (fun h => le_max_of_le_left (mv (hR.sup_le (hR.refl _) h)))
  · refine WithTop.coe_le_coe.mp ((le_price ?_).trans (hv x).symm.le)
    exact fun _ ha => WithTop.coe_le_coe.mpr (le_of_not_gt fun lt =>
      hmax.1 _ ha ⟨_, h, hR.refl _, lt⟩)

private lemma normalize (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1) :
    ∃ v, IsPrice R v ∧ v u = 1 := by
  -- Prescribe the price 1 for u and hence the price n for u ^ n.
  let L := AddSubmonoid.multiples (ofMul u, (1 : ℝ))
  have h1 : (ofMul u, (1 : ℝ)) ∈ L := ⟨1, one_smul _ _⟩
  obtain ⟨v, hv, he, _⟩ := hR.realize hu h1 (le_refl L) (by
    rintro _ _ ⟨i, rfl⟩ ⟨m, rfl⟩ ha
    change R (u ^ i) (u ^ m) at ha
    change i • (1 : ℝ) ≤ m • (1 : ℝ)
    simp only [nsmul_eq_mul, mul_one, Nat.cast_le]
    by_contra! hmi
    have g := hR.trans (hR.pow_mono u (show m + 1 ≤ i from hmi)) ha
    exact hn (hR.cancel (c := u ^ m) (by rwa [one_mul, ← pow_succ'])))
  exact ⟨v, hv, he _ _ h1⟩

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
          rintro _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ _ _ => or_self_iff.mp⟩)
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

variable {L U : A → ℝ → Prop} {c : ℝ}

omit [SemilatticeSup A] in
/-- Repeating an assignment multiplies its price by the number of repetitions. -/
private lemma price_pow_mem {P : AddSubmonoid (Additive A × ℝ)} {p : ℝ}
    (h : (ofMul x, p) ∈ P) (n : ℕ) : (ofMul (x ^ n), n * p) ∈ P := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem h n

/-- Tropical price extension principle. -/
theorem Compatible.extend
    [SupDistrib A]
    (hR : Compatible R) (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U)
    (h : Consistent R L U)
    : ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  let lower : AddSubmonoid (Additive A × ℝ) := {
    carrier := {z | L z.1.toMul z.2}
    zero_mem' := hC.one
    add_mem' := fun hx hy => hC.mul hx hy }
  let upper : AddSubmonoid (Additive A × ℝ) := {
    carrier := {z | U z.1.toMul z.2}
    zero_mem' := hC.upper hC.one
    add_mem' := fun hx hy => hC.mul_upper hx hy }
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
          by
            intro S hS c d g
            rw [SupDistrib.sup_mul]
            rcases g with g | g
            · rw [mul_right_comm, mul_right_comm y]
              exact hS.trans (hS.mul_right _ g) (hS.of_le le_sup_left)
            · rw [mul_assoc, mul_assoc x]
              exact hS.trans (hS.mul_left _ g) (hS.of_le le_sup_right)
        ⟩)
      (by
        rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
        obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
        have unit := price_pow_mem (P := upper) (x := u) (p := c) hc k
        apply hqp.not_ge
        apply le_of_amortized (k * c)
        intro n _
        have left := price_pow_mem (P := lower) (x := x) (p := p) hx n
        have right := price_pow_mem (P := upper) (x := y) (p := q) hy n
        exact h left (hC.mul_upper right unit) (hk n))
  have sub : lower ≤ upper := fun _ hx => hC.upper hx
  obtain ⟨v, hv, he, hb⟩ := hs.realize (fun x => (hu x).imp fun _ => hRS _ _)
    (U := upper) (c := c) hc sub (by
      intro x y hx hy hxy
      exact le_of_not_gt fun hlt => hall _ _ ⟨_, _, hx, hy, hlt⟩ hxy)
  exact ⟨v, hv.weaken hRS, he, hb⟩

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
