/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Bits
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

section Pi

variable {I : Type*} {F : I → Type*} [∀ i, Field (F i)]
variable {k : ℕ}

/--
If palette realizes arbitrary restrictions on every tag-fiber,
add k colors to realize the whole product.
-/
private theorem mixer
    (tag : I → ℕ) (th : ∀ i, tag i < 2 ^ k)
    (d : List (∀ i, F i))
    (seed : ∀ (j : ℕ) (x : ∀ i, F i), ∃ y ∈ bits 1 d, ∀ i, tag i = j → y i = x i)
    : ∃ l : List (∀ i, F i), l.length = d.length + k ∧ Full l := by
  induction k generalizing tag d with
  | zero =>
    refine ⟨d, rfl, fun x => ?_⟩
    obtain ⟨y, h, e⟩ := seed 0 x
    simpa [show y = x from funext fun i => e i (by simpa using th i)] using h
  | succ k ih =>
    let a (i) : F i := if tag i % 2 = 0 then 0 else 1
    have small (i) : tag i / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (th i)
    obtain ⟨l, dl, h⟩ :=
      ih (fun i => tag i / 2) small (a :: d) (by
        intro j x
        obtain ⟨y, p, f⟩ := seed (2 * j) x
        obtain ⟨z, q, g⟩ := seed (2 * j + 1) (x - y)
        rw [bits]
        refine ⟨_, ⟨_, p, _, q, rfl⟩, fun i hi => ?_⟩
        by_cases e : tag i % 2 = 0
        · simpa [a, e] using f i (by omega)
        · simp [a, e, g i (by omega)])
    simp at dl
    exact ⟨_, by omega, h⟩

private theorem product_full
    [Finite I] [∀ i, Finite (F i)] (bound : Nat.card (∀ i, F i) ≤ 2 ^ (2 ^ k))
    : ∃ l : List (∀ i, F i), l.length = 3 * k ∧ Full l := by
  classical
  let := Fintype.ofFinite I
  have size : Fintype.card I ≤ 2 ^ k := by
    apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    refine le_trans ?_ bound
    rw [Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod fun i _ => Finite.one_lt_card
  let tag (i : I) := ((Fintype.equivFin I) i).val
  have th (i) : tag i < 2 ^ k := lt_of_lt_of_le (Fin.isLt _) size
  have inj : Function.Injective tag := Fin.val_injective.comp (Fintype.equivFin I).injective
  have bd (i) : Nat.card (F i) ≤ 2 ^ (2 ^ k) :=
    (Nat.card_le_card_of_surjective _ (Function.surjective_eval (β := F) i)).trans bound
  choose b len full using fun i => field_full (F i) k (bd i)
  let d := List.ofFn (fun j : Fin (2 * k) => fun i => (b i)[j.val]'(by rw [len]; exact j.isLt))
  have row (i) : d.map (Pi.evalRingHom F i) = b i := by
    refine List.ext_getElem (by simp [d, len]) (fun j _ _ => ?_)
    simp only [d, List.getElem_map, List.getElem_ofFn]
    rfl
  obtain ⟨l, dl, h⟩ :=
    mixer tag th d (by
      intro j x
      by_cases e : ∃ i, tag i = j
      · obtain ⟨i, rfl⟩ := e
        have f := full i (x i)
        rw [← row] at f
        obtain ⟨y, p, q⟩ := bits_map_lift _ _ _ f
        exact ⟨_, p, fun i' t => by obtain rfl := inj t; exact q⟩
      · exact ⟨_, bits_zero _ _, fun i t => False.elim (e ⟨_, t⟩)⟩)
  simp only [d, List.length_ofFn] at dl
  exact ⟨_, by omega, h⟩

end Pi

variable {A B : Type*} [CommRing A] [CommRing B]

def Covers (f : A →+* B) (l : List A) := ∀ x, ∃ y ∈ bits 1 l, f y = x

theorem lift_cover (f : A →+* B) (s : Function.Surjective f) {l : List B} (g : Full l)
    : ∃ d, d.length = l.length ∧ Covers f d := by
  choose p t using s
  refine ⟨l.map p, by simp, fun x => bits_map_lift f _ _ ?_⟩
  simpa [List.map_map, Function.comp_def, t] using g x

/-- Lift the colors for the product of the residue fields directly to `A`.
Their values cover every class modulo the nilradical. -/
theorem residue_cover (A : Type*) [CommRing A] [Finite A] (k : ℕ)
    (bound : Nat.card A ≤ 2 ^ (2 ^ k)) :
    ∃ d : List A, d.length = 3 * k ∧ Covers (Ideal.Quotient.mk (nilradical A)) d := by
  let (i : MaximalSpectrum A) := Ideal.Quotient.field i.asIdeal
  have (i : MaximalSpectrum A) : Finite (A ⧸ i.asIdeal) :=
    Finite.of_surjective _ Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mk (nilradical A)
  let e := (IsArtinianRing.quotNilradicalEquivPi A).toRingEquiv
  let f := e.toRingHom.comp q
  have sur : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  obtain ⟨l, len, h⟩ := product_full ((Nat.card_le_card_of_surjective f sur).trans bound)
  obtain ⟨d, ld, cover⟩ := lift_cover f sur h
  refine ⟨d, ld.trans len, fun x => ?_⟩
  obtain ⟨y, hy, eq⟩ := cover (e x)
  exact ⟨y, hy, e.injective eq⟩

end OAI.NumberTheory.RankCircuits.SQ.Sampling
