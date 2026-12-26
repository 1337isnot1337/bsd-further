/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Selector

/-!
# Increasing differences for the selector order

Shear the two copies of a selector by different matrices at its two
sites. Their product is triangular, so the diagonal survives a face
projection. The other sites never learn the selector.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Selector.Test

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft_zero)
open scoped Classical

variable {X I : Type} [Finite X] [Fintype I] (D : Test X)

omit [Finite X] in
private lemma free (a : Site) (u : I → ℚ) :
    D.p.score (View.atom a I) (fun _ => 0) u ≤ 0 := by
  rw [D.p.sc_atom, Tariff.marks_eq, Tariff.cold_c, soft_zero]
  simpa only [WithBot.coe_zero, add_zero] using
    Finset.sup_le (s := Finset.univ) (f := fun i => (Tariff.cold ℚ).scalar (u i))
      (fun i _ => Tariff.cold_scalar_nonpos _)

private def wide (I : Type) := D.V.prod ((View.atom D.a I).prod (View.atom D.b I))

private def wideW (B : I → Term) (p : X × I × I) :=
  (B p.2.1).1 (D.x p.1) + (B p.2.2).2 (D.y p.1)

omit [Finite X] [Fintype I] in
private lemma wide_score (B : I → Term) : (D.wide I).Score (D.wideW B) :=
  .add (.site D.a fun _ _ h => congrArg₂ (fun i j => (B i).1 j) (h.2.1 rfl) (D.hx h.1))
    (.site D.b fun _ _ h => congrArg₂ (fun i j => (B i).2 j) (h.2.2 rfl) (D.hy h.1))

private lemma change_basis (A B : I → Term) (U V : I × I → ℚ)
    (hu : ∀ i j, U (i, j) ≠ 0 → (B i).1 ≤ (A j).1)
    (hv : ∀ i j, V (i, j) ≠ 0 → (B i).2 ≤ (A j).2) :
    D.p.score (D.wide I) (D.wideW B)
      (fun p => ∑ j, U (p.2.1, j) * V (p.2.2, j)) ≤ D.charge A := by
  let L := (D.sites I).prod ((View.atom D.a (I × I)).prod (View.atom D.b (I × I)))
  let E := X × I × I
  let f (z : E × I) := z.1
  let g (z : E × I) := ((z.1.1, z.2), (z.1.2.1, z.2), (z.1.2.2, z.2))
  let T (z : E × I) := U (z.1.2.1, z.2) * V (z.1.2.2, z.2)
  have push : View.push f T = fun p => ∑ j, U (p.2.1, j) * V (p.2.2, j) := by
    funext p
    let e : I ≃ {z // f z = p} := ⟨fun i => ⟨(p, i), rfl⟩, fun z => z.val.2,
      fun _ => rfl, fun z => Subtype.ext (Prod.ext z.property.symm rfl)⟩
    let _ := Fintype.ofEquiv _ e
    rw [View.push, finsum_eq_sum_of_fintype, ← e.sum_comp]; rfl
  have le : (D.wide I).comap f ≤ L.comap g := by
    intro a p q h
    exact ⟨h.1.1, fun e => (Prod.mk.inj (h.2.1 e)).1, fun e => (Prod.mk.inj (h.2.2 e)).1⟩
  let Z := {p : (X × I) × (I × I) × (I × I) | p.1.2 = p.2.1.2 ∧ p.1.2 = p.2.2.2}
  have box : Box L Z := by
    intro p h
    obtain ⟨q, hq, r⟩ := h D.a
    obtain ⟨q', hq', r'⟩ := h D.b
    exact ⟨(r.1.2 (by simp)).trans (hq.1.trans (congrArg Prod.snd (r.2.1 rfl)).symm),
      (r'.1.2 (by simp)).trans (hq'.2.trans (congrArg Prod.snd (r'.2.2 rfl)).symm)⟩
  let M := (fun _ : X × I => (1 : ℚ))
  let s (p : (X × I) × (I × I) × (I × I)) := D.w A p.1 + (0 + 0)
  have hs : L.Score s := (D.scored A).prod ((View.Score.const 0).prod (.const 0))
  rw [← push, ← D.p.sc_comap (D.wide_score B)]
  have fl := (D.p.flux_ultra (by simp [Tariff.cold]) le).score
    ((D.wide_score B).comap f le) T
  rw [WithBot.coe_zero, add_zero] at fl
  refine fl.trans ?_
  have hsc : D.p.score (L.comap g) (D.wideW B ∘ f) T ≤
      D.p.score (L.comap g) (s ∘ g) T := by
    apply D.p.sc_order ((D.wide_score B).comap f le) (hs.comap g le_rfl)
    intro z hz
    exact (add_le_add (hu _ _ (left_ne_zero_of_mul hz) _) (hv _ _ (right_ne_zero_of_mul hz) _)).trans
      (by simp [s, g, f, w, eval])
  have e : D.p.score (L.comap g) (s ∘ g) T =
      D.p.score L s (Z.indicator (tmul M (tmul U V))) := by
    refine D.p.sc_embed g ?_ (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) ?_ ?_
    · rintro ⟨⟨x, i, j⟩, k⟩ ⟨⟨x', i', j'⟩, k'⟩ h
      simp only [g, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩, rfl, _⟩; rfl
    · intro z
      simp [T, Z, g, tmul, M]
    · rintro ⟨⟨x, k⟩, ⟨i, u⟩, j, v⟩ h
      obtain ⟨rfl, rfl⟩ : k = u ∧ k = v := (Set.indicator_apply_ne_zero.mp h).1
      exact ⟨((x, i, j), _), rfl⟩
  refine (hsc.trans_eq e).trans ((D.p.sc_box box _ _).trans ?_)
  dsimp only [s, L]
  rw [D.p.sc_prod (D.scored A) ((View.Score.const 0).prod (.const 0)),
    D.p.sc_prod (.const 0) (.const 0)]
  exact add_le_of_nonpos_right (add_nonpos (D.free _ U) (D.free _ V))

private lemma shear (A B : I → Term) (U V : I × I → ℚ)
    (hu : ∀ i j, U (i, j) ≠ 0 → (B i).1 ≤ (A j).1)
    (hv : ∀ i j, V (i, j) ≠ 0 → (B i).2 ≤ (A j).2)
    (φ : I → ℝ)
    (diag : ∀ i, ∑ j, U (i, j) * V (i, j) = 1)
    (tri : ∀ i k, i ≠ k → ∑ j, U (i, j) * V (k, j) ≠ 0 → φ k < φ i) :
    D.charge B ≤ D.charge A := by
  let T (p : X × I × I) : ℚ := if p.2.1 = p.2.2 then 1 else 0
  have e : D.charge B = D.p.score (D.wide I) (D.wideW B) T := by
    refine D.p.sc_embed (fun p => (p.1, p.2, p.2)) ?_ ?_ (fun _ _ => rfl) ?_ ?_
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      simpa using h
    · intro a p q
      simp [sites, tags, ghzView, wide, or_imp]
    · simp [T]
    · rintro ⟨x, i, k⟩ h
      have : i = k := by simpa [T] using h
      subst k; exact ⟨(x, i), rfl⟩
  let d (p : X × I × I) := φ p.2.1 + -φ p.2.2
  have hw : (D.wide I).Score d :=
    .add (.site D.a fun _ _ h => congrArg φ (h.2.1 rfl))
      (.site D.b fun _ _ h => congrArg (fun i => -φ i) (h.2.2 rfl))
  rw [e]
  refine le_trans (D.p.sc_face (D.wide_score B) hw ?_ ?_) (D.change_basis A B U V hu hv)
  · rintro ⟨x, i, k⟩ h
    by_cases hi : i = k
    · simp [d, hi]
    simpa [d, ← sub_eq_add_neg] using (tri i k hi h).le
  · rintro ⟨x, i, k⟩
    by_cases hi : i = k
    · simp [hi, d, T, diag]
    by_cases h : ∑ j, U (i, j) * V (k, j) = 0
    · simp [T, hi, h]
    have hn := sub_ne_zero.mpr (tri i k hi h).ne'
    simp [T, hi, d, ← sub_eq_add_neg, hn]

lemma exchange {x x' y y' : Weights} (hx : x ≤ x') (hy : y ≤ y') :
    D.Le ({(x, y')} + {(x', y)}) ({(x, y)} + {(x', y')}) := by
  apply Le.of_cost
  intro K
  obtain ⟨I, _, F, rfl⟩ := bundle_onto K
  let A : Bool ⊕ I → Term := Sum.elim (fun b => if b then (x', y') else (x, y)) F
  let B : Bool ⊕ I → Term := Sum.elim (fun b => if b then (x', y) else (x, y')) F
  have he : bundle A = {(x, y)} + {(x', y')} + bundle F := by
    simp [bundle, Fintype.sum_sum_type, A, add_comm]
  have hf : bundle B = {(x, y')} + {(x', y)} + bundle F := by
    simp [bundle, Fintype.sum_sum_type, B, add_comm]
  rw [← he, ← hf, cost_bundle, cost_bundle]
  let o : Bool ⊕ I := .inl false
  let t : Bool ⊕ I := .inl true
  let U (p : (Bool ⊕ I) × (Bool ⊕ I)) : ℚ :=
    if p.1 = p.2 ∨ p = (o, t) then 1 else 0
  let V (p : (Bool ⊕ I) × (Bool ⊕ I)) : ℚ :=
    if p.1 = o then (if p.2 = t then 1 else 0) else
      if p = (t, o) then -1 else if p.1 = p.2 then 1 else 0
  refine D.shear A B U V ?_ ?_ (fun i => if i = t then 1 else 0) ?_ ?_
  · rintro ((_ | _) | i) ((_ | _) | j) <;> simp [U, o, t, A, B, hx]; rintro rfl; exact le_rfl
  · rintro ((_ | _) | i) ((_ | _) | j) <;> simp [V, o, t, A, B, hy]; rintro rfl; exact le_rfl
  · rintro ((_ | _) | i) <;> simp [Fintype.sum_sum_type, U, V, o, t]
  · rintro ((_ | _) | i) ((_ | _) | j) <;> simp [Fintype.sum_sum_type, U, V, o, t]

end OAI.NumberTheory.BSD.RADCOM.Sep.Selector.Test
