/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Radius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Set

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
namespace Fog

variable {p : Fog}

private theorem tight_pick
    {a b c : ℂ} (ha : p.B 0 a) (hb : p.B 0 b) (hc : p.B 0 c) (h : p.Tight 0 (a + b * c))
    : p.Tight 0 a ∨ p.Tight 0 b := by
  have ht := p.nonarch a (b * c)
  rw [h] at ht
  rcases le_max_iff.mp ht with h | h
  · exact .inl (le_antisymm ha h)
  · refine .inr (le_antisymm hb (h.trans ?_))
    rw [map_mul]
    exact mul_le_of_le_one_right (p.v.nonneg _) (p.ble.mp hc)

/--
Choosing a residue avoiding a family of affine hyperplanes
(here on a line).
-/
private theorem choose_shift
    {J R : Type*} [Fintype J] [Fintype R]
    (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ) (sb : ∀ t, p.B 0 (s t)) (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (a b : J → ℂ) (ha : ∀ j, p.B 0 (a j)) (hb : ∀ j, p.B 0 (b j))
    : ∃ t, ∀ j, p.Tight 0 (a j) ∨ p.Tight 0 (b j) → p.Tight 0 (a j + b j * s t) := by
  by_contra! H
  choose j h₁ h₂ using H
  obtain ⟨t, t', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt j hcard
  have E := h₂ t'
  rw [← he] at E
  let u := j t
  let F := fun t => a u + b u * s t
  have fb (x) : p.B 0 (F x) := (ha _).add ((hb _).lmul (sb _))
  have nb : ¬ p.Tight 0 (b u) := by
    intro h
    have ht : p.Tight 0 (F t - F t') := by
      dsimp [F]
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact h.mul₀ (sep _ _ hne)
    rw [sub_eq_add_neg, ← mul_neg_one (F t')] at ht
    exact (tight_pick (fb t) (fb t') p.b1.neg ht).elim (h₂ t) E
  have ht : p.Tight 0 (F t + b u * - s t) := by
    dsimp [F]
    rw [mul_neg, add_neg_cancel_right]
    exact (h₁ t).resolve_right nb
  exact h₂ t ((tight_pick (fb _) (hb _) (sb t).neg ht).resolve_right nb)

/--
Let finitely many linear forms on ℂ^I be defined over K, with I finite.
Suppose K contains more distinct residues than there are forms. If all forms
take integral values at x, they do so at some K-valued y, and each form
that takes a unit value at x also takes a unit value at y.
-/
theorem descend
    {J R I : Type*} [Fintype J] [Fintype R] [Fintype I]
    (K : Subfield ℂ)
    (hcard : Fintype.card J < Fintype.card R)
    (s : R → ℂ)
    (sb : ∀ t, p.B 0 (s t)) (sk : ∀ t, s t ∈ K) (sep : ∀ t t', t ≠ t' → p.Tight 0 (s t - s t'))
    (L : J → (I → ℂ) →ₗ[ℂ] ℂ)
    (mem : ∀ z, (∀ i, z i ∈ K) → ∀ j, L j z ∈ K)
    (x : I → ℂ) (hx : ∀ j, p.B 0 (L j x)) :
    ∃ y : I → ℂ, (∀ i, y i ∈ K) ∧ (∀ j, p.B 0 (L j y)) ∧
      ∀ j, p.Tight 0 (L j x) → p.Tight 0 (L j y) := by
  classical
  rw [pi_eq_sum_univ' x] at hx ⊢
  generalize (Finset.univ : Finset I) = S at hx ⊢
  induction S using Finset.induction_on generalizing L with
  | empty => exact ⟨0, fun _ => K.zero_mem, by simpa using hx, by simp⟩
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk] at hx ⊢
    set e : I → ℂ := Pi.single k 1
    have ke (i) : e i ∈ K := by simp [e, Pi.single_apply, ite_mem]
    by_cases h : ∀ j, L j e = 0
    · simp only [map_add, map_smul, h, smul_zero, zero_add] at hx ⊢
      exact ih L mem hx
    push Not at h
    obtain ⟨j, hj⟩ := h
    -- Normalize the column at a largest entry. All its ratios are integral.
    obtain ⟨r, _, hr⟩ :=
      Finset.exists_max_image Finset.univ (fun t => p.v (L t e)) ⟨j, Finset.mem_univ _⟩
    have pos := (p.v.pos hj).trans_le (hr j (Finset.mem_univ _))
    have nz : L r e ≠ 0 := fun h => pos.ne (by rw [h, map_zero])
    let b t := L t e / L r e
    have vb (t) : p.B 0 (b t) := by
      unfold b
      rw [p.ble, map_div₀]
      exact (div_le_one pos).mpr (hr t (Finset.mem_univ _))
    -- Project away this column before descending on the remaining summands.
    let M t := L t - b t • L r
    have kill (t) : M t e = 0 := by
      simp [M, b, nz]
    have decompose (t) (a : ℂ) (z : I → ℂ) :
        L t (a • e + z) = M t z + b t * L r (a • e + z) := by
      rw [← sub_eq_iff_eq_add]
      change M t (a • e + z) = M t z
      rw [map_add, map_smul, kill, smul_zero, zero_add]
    let w : I → ℂ := ∑ i ∈ S, x i • Pi.single i 1
    have vm (t) : p.B 0 (M t w) := by
      rw [eq_sub_of_add_eq (decompose t (x k) w).symm]
      exact (hx t).sub ((vb t).lmul (hx r))
    have km (z : I → ℂ) (hz : ∀ i, z i ∈ K) (t) : M t z ∈ K :=
      K.sub_mem (mem z hz t) (K.mul_mem (K.div_mem (mem e ke t) (mem e ke r)) (mem z hz r))
    obtain ⟨z, kz, vz, ez⟩ := ih M km vm
    -- Move along e to give the pivot row the chosen residue.
    obtain ⟨u, ok⟩ := choose_shift hcard s sb sep (fun t => M t z) b vz vb
    let c := (s u - L r z) / L r e
    have kc : c ∈ K := K.div_mem (K.sub_mem (sk u) (mem z kz r)) (mem e ke r)
    have restore (t) : L t (c • e + z) = M t z + b t * s u := by
      unfold c
      rw [decompose, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz, sub_add_cancel]
    refine ⟨c • e + z, fun i => K.add_mem (K.mul_mem kc (ke i)) (kz i), ?_, ?_⟩
    · intro t
      rw [restore]
      exact (vz t).add ((vb t).lmul (sb u))
    · intro t ht
      rw [restore]
      rw [decompose] at ht
      exact ok t ((tight_pick (vm t) (vb t) (hx r) ht).imp_left (ez t))

end Fog
end OAI.NumberTheory.RankCircuits.Crystal
