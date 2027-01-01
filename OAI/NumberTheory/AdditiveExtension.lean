/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Extending additive prescriptions

Differences turn a nonempty additive relation into a subgroup of the product.
The same construction applies to the totals of finite words, where concatenation
supplies addition and the marginal counts record the prescribed inputs.
-/

namespace OAI.NumberTheory.AdditiveExtension

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- An additive prescription extends into an injective abelian group exactly
when it assigns at most one value to each input. -/
public theorem extend_add_iff (h : Module.Baer ℤ A) (R : G → A → Prop)
    (add : ∀ x y a b, R x a → R y b → R (x + y) (a + b)) :
    (∃ f : G →+ A, ∀ x a, R x a → f x = a) ↔
      ∀ x a b, R x a → R x b → a = b := by
  constructor
  · rintro ⟨f, hf⟩ x a b ha hb
    exact (hf x a ha).symm.trans (hf x b hb)
  intro unique
  by_cases inhabited : ∃ x a, R x a
  swap
  · exact ⟨0, fun x a ha => (inhabited ⟨x, a, ha⟩).elim⟩
  obtain ⟨x₀, a₀, h₀⟩ := inhabited
  let D : AddSubgroup (G × A) :=
    { carrier := {z | ∃ p q : G × A, R p.1 p.2 ∧ R q.1 q.2 ∧ z = p - q}
      zero_mem' := ⟨(x₀, a₀), (x₀, a₀), h₀, h₀, (sub_self _).symm⟩
      add_mem' := by
        rintro _ _ ⟨p, q, hp, hq, rfl⟩ ⟨u, v, hu, hv, rfl⟩
        exact ⟨p + u, q + v, add _ _ _ _ hp hu, add _ _ _ _ hq hv, (add_sub_add_comm ..).symm⟩
      neg_mem' := by
        rintro _ ⟨p, q, hp, hq, rfl⟩
        exact ⟨q, p, hq, hp, neg_sub ..⟩ }
  let i : D →+ G := (AddMonoidHom.fst _ _).comp D.subtype
  have inj : Function.Injective i := by
    intro u v huv
    have hz : (u.val - v.val).1 = 0 := sub_eq_zero.mpr huv
    obtain ⟨⟨x, a⟩, ⟨y, b⟩, ha, hb, e⟩ := D.sub_mem u.property v.property
    rw [e] at hz
    obtain rfl : x = y := sub_eq_zero.mp hz
    obtain rfl : a = b := unique _ a b ha hb
    exact Subtype.ext (sub_eq_zero.mp (e.trans (sub_self _)))
  obtain ⟨f, hf⟩ := h.extension_property_addMonoidHom i inj
    ((AddMonoidHom.snd _ _).comp D.subtype)
  refine ⟨f, ?_⟩
  intro x a ha
  have mem : (x, a) ∈ D :=
    ⟨(x, a) + (x₀, a₀), (x₀, a₀), add _ _ _ _ ha h₀, h₀, (add_sub_cancel_right ..).symm⟩
  exact DFunLike.congr_fun hf ⟨(x, a), mem⟩

/-- All real extensions agree precisely on the saturation of the differences
of prescribed inputs. Outside it one can count copies of a new generator. -/
public theorem forced_value_iff (R : G → ℝ → Prop) (zero : R 0 0)
    (add : ∀ x y a b, R x a → R y b → R (x + y) (a + b))
    (exists_ext : ∃ f : G →+ ℝ, ∀ x a, R x a → f x = a) (z : G) :
    (∀ f g : G →+ ℝ, (∀ x a, R x a → f x = a) → (∀ x a, R x a → g x = a) →
      f z = g z) ↔
    ∃ (n : ℕ) (p q : G) (a b : ℝ), 0 < n ∧ R p a ∧ R q b ∧ p + n • z = q := by
  constructor
  · intro agree
    by_contra outside
    have le_count {p q : G} {a b : ℝ} {n m : ℕ} (hp : R p a) (hq : R q b)
        (e : p + n • z = q + m • z) : n ≤ m := by
      by_contra! h
      refine outside ⟨n - m, p, q, a, b, Nat.sub_pos_of_lt h, hp, hq, ?_⟩
      apply add_right_cancel (b := m • z)
      rw [add_assoc, ← add_smul, Nat.sub_add_cancel h.le, e]
    let count (x : G) (t : ℝ) :=
      ∃ (p : G) (a : ℝ) (n : ℕ), R p a ∧ x = p + n • z ∧ t = n
    have closed : ∀ x y a b, count x a → count y b → count (x + y) (a + b) := by
      rintro _ _ _ _ ⟨p, a, n, hp, rfl, rfl⟩ ⟨q, b, m, hq, rfl, rfl⟩
      refine ⟨p + q, a + b, n + m, add _ _ _ _ hp hq, ?_, (Nat.cast_add ..).symm⟩
      rw [add_smul, add_add_add_comm p]
    obtain ⟨d, hd⟩ := (extend_add_iff (Module.Baer.of_divisible ℝ) count closed).mpr (by
      rintro _ _ _ ⟨p, a, n, hp, rfl, rfl⟩ ⟨q, b, m, hq, e, rfl⟩
      exact congrArg Nat.cast ((le_count hp hq e).antisymm (le_count hq hp e.symm)))
    have dz : d z = 1 := hd z 1 ⟨0, 0, 1, zero, by simp, Nat.cast_one.symm⟩
    obtain ⟨f, hf⟩ := exists_ext
    have ext : ∀ x a, R x a → (f + d) x = a := by
      intro x a ha
      have dx : d x = 0 := hd x 0 ⟨x, a, 0, ha, by simp, Nat.cast_zero.symm⟩
      rw [AddMonoidHom.add_apply, hf x a ha, dx, add_zero]
    have eq := agree (f + d) f ext hf
    rw [AddMonoidHom.add_apply, dz, add_eq_left] at eq
    exact one_ne_zero eq
  · rintro ⟨n, p, q, a, b, hn, hp, hq, e⟩ f g hf hg
    have eval (u : G →+ ℝ) (hu : ∀ x t, R x t → u x = t) : a + n • u z = b := by
      rw [← hu p a hp, ← map_nsmul, ← map_add, e, hu q b hq]
    exact nsmul_right_injective hn.ne' (add_left_cancel ((eval f hf).trans (eval g hg).symm))

section Marginal

open scoped Classical

variable {S X : Type} {B : S → Type}

/-- One letter contributes one unit of length and one count at each site.
Length is needed even when there are no sites. -/
@[expose] public noncomputable def marginal (c : ∀ s, X → B s) (x : X) :
    ℤ × (∀ s, B s → ℤ) :=
  (1, fun s a => if c s x = a then 1 else 0)

/-- Equal marginal vectors on a common index type amount to independent
permutations at each site. Only the index type needs to be finite. -/
public theorem sum_marginal_eq_iff (c : ∀ s, X → B s) {I : Type} [Fintype I] (x y : I → X) :
    (∑ i, marginal c (x i)) = ∑ i, marginal c (y i) ↔
      ∀ s, ∃ e : Equiv.Perm I, ∀ i, c s (x i) = c s (y (e i)) := by
  constructor
  · intro h s
    have card (a : B s) :
        Fintype.card {i // c s (x i) = a} = Fintype.card {i // c s (y i) = a} := by
      have counts := congrArg (fun p : ℤ × (∀ t, B t → ℤ) => p.2 s a) h
      simp only [Prod.snd_sum, Finset.sum_apply, marginal, Finset.sum_boole] at counts
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact Nat.cast_injective (R := ℤ) counts
    let e := fun a => Fintype.equivOfCardEq (card a)
    exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · intro h
    apply Prod.ext
    · simp only [Prod.fst_sum, marginal]
    · funext s a
      obtain ⟨e, he⟩ := h s
      simp only [Prod.snd_sum, Finset.sum_apply, marginal]
      apply Fintype.sum_equiv e
      intro i
      rw [he i]

/-- Word totals prescribe an additive functional on marginal vectors exactly
when the score total depends only on the site histograms. -/
public theorem extend_marginal_iff (c : ∀ s, X → B s) (w : X → ℝ) :
    (∃ f : ℤ × (∀ s, B s → ℤ) →+ ℝ, ∀ x, f (marginal c x) = w x) ↔
    ∀ (I : Type) [Fintype I] (x y : I → X),
      (∀ s, ∃ e : Equiv.Perm I, ∀ i, c s (x i) = c s (y (e i))) →
        ∑ i, w (x i) = ∑ i, w (y i) := by
  constructor
  · rintro ⟨f, hf⟩ I _ x y h
    have e := congrArg f ((sum_marginal_eq_iff c x y).mpr h)
    simpa only [map_sum, hf] using e
  intro consistent
  let R (p : ℤ × (∀ s, B s → ℤ)) (a : ℝ) :=
    ∃ (I : Type) (_ : Fintype I) (x : I → X), (∑ i, marginal c (x i)) = p ∧ (∑ i, w (x i)) = a
  have closed : ∀ p q a b, R p a → R q b → R (p + q) (a + b) := by
    rintro _ _ _ _ ⟨I, iI, x, rfl, rfl⟩ ⟨J, iJ, y, rfl, rfl⟩
    refine ⟨I ⊕ J, inferInstance, Sum.elim x y, ?_, ?_⟩
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have unique : ∀ p a b, R p a → R p b → a = b := by
    rintro _ _ _ ⟨I, iI, x, rfl, rfl⟩ ⟨J, iJ, y, eq, rfl⟩
    have length : Fintype.card I = Fintype.card J := by
      have h := congrArg Prod.fst eq.symm
      simpa [Prod.fst_sum, marginal] using h
    let e := Fintype.equivOfCardEq length
    have same : (∑ i, marginal c (x i)) = ∑ i, marginal c (y (e i)) :=
      eq.symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    exact (consistent I x (y ∘ e) ((sum_marginal_eq_iff c x (y ∘ e)).mp same)).trans
      (Fintype.sum_equiv e _ _ fun _ => rfl)
  obtain ⟨f, hf⟩ := (extend_add_iff (Module.Baer.of_divisible ℝ) R closed).mpr unique
  exact ⟨f, fun x => hf _ _ ⟨Unit, inferInstance, fun _ => x, by simp, by simp⟩⟩

end Marginal
end OAI.NumberTheory.AdditiveExtension
