/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frames.Domain
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quantitative thickness estimate using rank-one expansions

Sample an integer vector `r` uniformly from `{1, …, N}ⁿ`. Stretch by `N` along
`r`, fixing its orthogonal complement, then scale by `1 / (t + 1)` to restore
determinant one. Count short vectors in the image of any fixed lattice as
`N` tends to infinity. This elementary route avoids a Siegel integral.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix Filter

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Blow

def N (n : Type*) [Fintype n] (t : ℕ) : ℕ := (t + 1) ^ Fintype.card n

omit [DecidableEq n] in
theorem N_pos (t : ℕ) : 0 < N n t := by unfold N; positivity

abbrev Sample (n : Type*) [Fintype n] (t : ℕ) := n → Fin (N n t)

instance {t : ℕ} : NeZero (N n t) := ⟨(N_pos t).ne'⟩

variable {t : ℕ}

def r (s : Sample n t) (j : n) : ℝ := 1 + ((s j).val : ℝ)

variable [Nonempty n]

omit [DecidableEq n] in
private theorem r_sq_pos (s : Sample n t) : 0 < r s ⬝ᵥ r s := by
  refine Finset.sum_pos ?_ Finset.univ_nonempty
  intro j _
  unfold r
  positivity

def coeff (s : Sample n t) := ((N n t : ℝ) - 1) / (r s ⬝ᵥ r s)

omit [DecidableEq n] in
private theorem coeff_mul (s : Sample n t) : coeff s * (r s ⬝ᵥ r s) = (N n t : ℝ) - 1 :=
  div_mul_cancel₀ _ (r_sq_pos s).ne'

/-- Add `N - 1` times the orthogonal projection onto the line through `r s`. -/
def raw (s : Sample n t) : Matrix n n ℝ :=
  1 + vecMulVec (coeff s • r s) (r s)

def mat (s : Sample n t) := ((t : ℝ) + 1)⁻¹ • raw s

theorem det (s : Sample n t) : (mat s).det = 1 := by
  rw [mat, det_smul, raw, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul, coeff_mul, add_sub_cancel, inv_pow]
  unfold N
  push_cast
  exact inv_mul_cancel₀ (by positivity)

def A (s : Sample n t) : GL n ℝ :=
  GeneralLinearGroup.mkOfDetNeZero (mat s) (by simp [det])

theorem abdet_A (s : Sample n t) : abdet (A s) = 1 := by
  change |(mat s).det| = 1
  rw [det, abs_one]

private theorem raw_bounds (s : Sample n t) (v : n → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : (raw s *ᵥ v) ⬝ᵥ (raw s *ᵥ v) ≤ D ^ 2) :
    |r s ⬝ᵥ v| ≤ Fintype.card n * D ∧ ‖v‖ ≤ D := by
  let w := raw s *ᵥ v
  have expand (x : n → ℝ) :
      x ⬝ᵥ w = x ⬝ᵥ v + coeff s * (x ⬝ᵥ r s) * (r s ⬝ᵥ v) := by
    unfold w
    rw [raw, add_mulVec, one_mulVec, dotProduct_add, dotProduct_mulVec,
      vecMul_vecMulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hN : 1 ≤ (N n t : ℝ) := by exact_mod_cast N_pos (n := n) t
  have along : r s ⬝ᵥ w = N n t * (r s ⬝ᵥ v) := by
    rw [expand, coeff_mul]
    ring
  constructor
  · -- Bound each of the summands in the expanded dot product by N * D.
    have small : ‖w‖ ≤ D := le_of_sq_le_sq ((sup_sq_le_dot w).trans h) hD
    have pos := zero_lt_one.trans_le hN
    apply le_of_mul_le_mul_left _ pos
    rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, ← along]
    calc
      _ ≤ ∑ j, |r s j * w j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ : n, (N n t : ℝ) * D := by
        apply Finset.sum_le_sum
        intro j _
        have lower : 0 < r s j := by
          unfold r
          positivity
        rw [abs_mul, abs_of_pos lower]
        have upper : r s j ≤ N n t := by
          rw [r, add_comm]
          exact_mod_cast Nat.succ_le_of_lt (s j).isLt
        exact mul_le_mul upper ((norm_le_pi_norm w j).trans small) (abs_nonneg _) pos.le
      _ = _ := by simp [mul_left_comm]
  · -- The stretch cannot decrease squared length.
    have hc : 0 ≤ coeff s := div_nonneg (sub_nonneg.mpr hN) (r_sq_pos s).le
    apply le_of_sq_le_sq _ hD
    refine (sup_sq_le_dot v).trans (le_trans ?_ h)
    change v ⬝ᵥ v ≤ w ⬝ᵥ w
    have gain : w ⬝ᵥ w = v ⬝ᵥ v + (1 + N n t : ℝ) * coeff s * (r s ⬝ᵥ v) ^ 2 := by
      rw [expand, dotProduct_comm w (r s), along, dotProduct_comm w v, expand,
        dotProduct_comm v (r s)]
      ring
    rw [gain]
    exact le_add_of_nonneg_right (by positivity)

private theorem short_vector
    {s : Sample n t} {g : GL n ℝ} {δ : ℝ} (δ0 : 0 < δ) (bad : thick (A s * g) < δ ^ 2)
    : ∃ x : n → ℤ, Prim x ∧
        let v := g.val *ᵥ zv x
        let D := (t + 1 : ℝ) * δ
        |r s ⬝ᵥ v| ≤ Fintype.card n * D ∧ ‖v‖ ≤ D := by
  obtain ⟨x, px, e⟩ := exists_prim_min (gram (A s * g))
  refine ⟨x, px, raw_bounds s _ (by positivity) ?_⟩
  unfold thick at bad
  rw [← e, eval_gram, Units.val_mul, ← mulVec_mulVec] at bad
  change ((mat s *ᵥ g.val *ᵥ zv x) ⬝ᵥ (mat s *ᵥ g.val *ᵥ zv x)) < _ at bad
  rw [mat, smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, inv_mul_lt_iff₀ (by positivity)] at bad
  rw [mul_pow]
  exact bad.le

omit [DecidableEq n] in
private theorem max_coord (v : n → ℝ) : ∃ j, |v j| = ‖v‖ := by
  obtain ⟨j, _, h⟩ := Finset.exists_max_image _ (fun i => ‖v i‖) Finset.univ_nonempty
  exact ⟨
    j,
    (norm_le_pi_norm v j).antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => h k (Finset.mem_univ k))
  ⟩

section
omit [Nonempty n]
open Function

/-- Count from the least entry at `j` that satisfies the dot product bound. -/
private def offset (D : ℝ) (v : n → ℝ) (j : n) (s : Sample n t) : ℤ :=
  let first := sInf {a : Fin (N n t) | |r (update s j a) ⬝ᵥ v| ≤ D}
  (s j).val - (first.val : ℤ) + 1

/-- At a largest coordinate of `v`, each step changes the dot product by `‖v‖`
in absolute value. The two admissible dot products differ by at most `2 * D`. -/
private theorem offset_bound {D : ℝ} {v : n → ℝ} {j : n} {s : Sample n t}
    (hj : |v j| = ‖v‖) (h : |r s ⬝ᵥ v| ≤ D) :
    0 < offset D v j s ∧ (offset D v j s : ℝ) * ‖v‖ ≤ 2 * D + ‖v‖ := by
  let entries := {a : Fin (N n t) | |r (update s j a) ⬝ᵥ v| ≤ D}
  have mem : s j ∈ entries := by simpa [entries] using h
  let a := sInf entries
  have le : a.val ≤ (s j).val := Fin.le_def.mp (sInf_le mem)
  have bound : |r (update s j a) ⬝ᵥ v| ≤ D := csInf_mem (show entries.Nonempty from ⟨_, mem⟩)
  rw [show offset D v j s = ((s j).val : ℤ) - a.val + 1 from rfl]
  constructor
  · omega
  have diff : |r s ⬝ᵥ v - r (update s j a) ⬝ᵥ v| ≤ 2 * D :=
    (abs_sub _ _).trans ((add_le_add h bound).trans_eq (by ring))
  rw [← sub_dotProduct, dotProduct, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (by
      intro k _ ne
      simp [r, ne]), abs_mul, hj] at diff
  have nonneg : (a.val : ℝ) ≤ (s j).val := Nat.cast_le.mpr le
  simp only [Pi.sub_apply, r, update_self, add_sub_add_left_eq_sub,
    abs_of_nonneg (sub_nonneg.mpr nonneg)] at diff
  push_cast
  rw [add_mul, one_mul]
  exact add_le_add diff le_rfl

-- Overwriting entry `j` leaves the set of admissible replacements unchanged.
private theorem recover {D : ℝ} {v : n → ℝ} {s s' : Sample n t} {j : n} {a b}
    (e : update s j a = update s' j b) (h : offset D v j s = offset D v j s') :
    s = s' ∧ a = b := by
  have same (k : Fin (N n t)) : update s j k = update s' j k := by
    simpa using congrArg (fun f => update f j k) e
  have eq : s j = s' j := by
    apply Fin.ext
    simpa [offset, same] using h
  have original := same (s j)
  rw [update_eq_self, eq, update_eq_self] at original
  exact ⟨original, by simpa using congrFun e j⟩

end

def Bad (g : GL n ℝ) (δ : ℝ) (t : ℕ) : Set (Sample n t) := {s | thick (A s * g) < δ ^ 2}

theorem counting (g : GL n ℝ) {δ : ℝ} (δ0 : 0 < δ) (t : ℕ)
    : Nat.card (Bad g δ t) * N n t
      ≤ Nat.card (Sample n t) * Nat.card (ballPts g ((2 * Fintype.card n + 6) * δ * (t + 1))) := by
  let P := ballPts g ((2 * Fintype.card n + 6) * δ * (t + 1))
  have : Finite P := finite_ballPts ..
  choose x p short using fun s : Bad g δ t => short_vector δ0 s.property
  choose j mj using max_coord (n := n)
  let D := (t + 1 : ℝ) * δ
  let v s := g.val *ᵥ zv (x s)
  let B := Fintype.card n * D
  let d s := offset B (v s) (j (v s)) s.val
  -- Store the overwritten entry as a positive multiple of the primitive vector.
  have bounds s : 0 < d s ∧ (d s : ℝ) * ‖v s‖ ≤ 2 * B + ‖v s‖ :=
    offset_bound (mj _) (short s).1
  have mem (s) : d s • x s ∈ P := by
    change ‖g.val *ᵥ zv (d s • x s)‖ ≤ _
    rw [zv_zsmul, mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Int.cast_pos.mpr (bounds s).1)]
    apply (bounds s).2.trans
    have norm : ‖v s‖ ≤ D := (short s).2
    have hD : 0 ≤ D := by
      unfold D
      positivity
    unfold B
    unfold D at norm hD ⊢
    linarith only [norm, hD]
  let f : Bad g δ t × Fin (N n t) → Sample n t × P
    | (s, a) => (Function.update s.val (j (v s)) a, ⟨_, mem s⟩)
  have inj : Function.Injective f := by
    rintro ⟨s, a⟩ ⟨s', a'⟩ e
    have eq : Function.update s.val (j (v s)) a = Function.update s'.val (j (v s')) a' :=
      congrArg Prod.fst e
    obtain ⟨ed, ex⟩ :=
      prim_smul_unique (p s) (p s') (bounds s).1 (bounds s').1
        (congrArg Subtype.val (congrArg Prod.snd e))
    have ev : v s = v s' := congrArg (fun z => g.val *ᵥ zv z) ex
    unfold d at ed
    rw [ev] at eq ed
    obtain ⟨es, ea⟩ := recover eq ed
    exact Prod.ext (Subtype.ext es) ea
  simpa [Nat.card_prod, P] using Nat.card_le_card_of_injective f inj

end Blow

def threshold (d : ℕ) : ℝ := (2048 * (2 * d + 6 : ℝ))⁻¹

theorem threshold_pos (d) : 0 < threshold d := by unfold threshold; positivity

def error (d : ℕ) : ℝ := (1 / 256 : ℝ) ^ d

theorem error_pos (d) : 0 < error d := by unfold error; positivity

theorem error_le {d} (hd : 0 < d) : error d ≤ 1 / 256 :=
  pow_le_of_le_one (by norm_num) (by norm_num) hd.ne'

namespace Blow
variable [Nonempty n]

theorem rarely {g : GL n ℝ} (hg : g ∈ band)
    : ∀ᶠ t in atTop,
        (Nat.card (Bad g (threshold (Fintype.card n)) t) : ℝ) ≤
          Fintype.card (Sample n t) * error (Fintype.card n) := by
  let d := Fintype.card n
  let C := (2 * d + 6 : ℝ)
  let δ := threshold d
  have δ0 : 0 < δ := threshold_pos d
  have C0 : 0 < C := by unfold C; positivity
  have lim : Tendsto (fun t : ℕ => C * δ * (t + 1 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos C0 δ0)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (card_ballPts g)] with t ht
  let R := C * δ * (t + 1 : ℝ)
  have eq : 4 * R = ((1 / 2) * (1 / 256)) * (t + 1 : ℝ) := by
    change 4 * (C * (2048 * C)⁻¹ * _) = _
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr (N_pos (n := n) t))
  rw [← @Nat.card_eq_fintype_card (Sample n t), mul_assoc]
  have bound : (Nat.card (ballPts g R) : ℝ) ≤ error d * N n t := by
    apply ht.trans
    change (4 * R) ^ _ / abdet g ≤ _
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hg.1), eq, mul_pow, mul_pow, mul_assoc]
    unfold N
    push_cast
    rw [mul_comm (error d * _)]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (by norm_num) (by norm_num) Fintype.card_pos.ne').trans hg.1)
      (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  exact counting g δ0 t

end Blow
end OAI.NumberTheory.RankCircuits.Frames
