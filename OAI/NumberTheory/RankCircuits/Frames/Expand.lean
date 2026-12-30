/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frames.Domain

/-!
# Quantitative thickness estimate using generic row blow-ups

Uniformly sample an integer row `r` with entries in `[N, 2N)`, expand that
linear form by relative factor `N`, and restore determinant by overall
contraction. Count short vectors in the image of any fixed lattice as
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

def r (s : Sample n t) (j : n) : ℝ := N n t + ((s j).val : ℝ)

section
omit [DecidableEq n]
theorem N_ge (t : ℕ) : 1 ≤ (N n t : ℝ) := by exact_mod_cast N_pos t
theorem r_lower (s : Sample n t) (j) : (N n t : ℝ) ≤ r s j := by simp [r]
theorem r_pos (s : Sample n t) (j) : 0 < r s j :=
  lt_of_lt_of_le zero_lt_one ((N_ge _).trans (r_lower ..))
theorem r_upper (s : Sample n t) (j) : r s j ≤ 2 * (N n t : ℝ) := by
  rw [r, two_mul]
  exact add_le_add le_rfl (Nat.cast_le.mpr (s j).isLt.le)
end

def raw (i : n) (s : Sample n t) : Matrix n n ℝ :=
  (1 : Matrix ..).updateRow i (((N n t : ℝ) / r s i) • r s)

def mat (i : n) (s : Sample n t) := ((t : ℝ) + 1)⁻¹ • raw i s

theorem det (i : n) (s : Sample n t) : (mat i s).det = 1 := by
  have e (x : n → ℝ) : ((1 : Matrix ..).updateRow i x).det = x i := by
    have h := det_updateRow_sum 1 i x
    simpa [show (∑ k, x k • (1 : Matrix n n ℝ) k) = x from by ext; simp [Matrix.one_apply]] using h
  rw [mat, raw, det_smul, e, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (r_pos s i).ne', inv_pow]
  unfold N
  push_cast
  exact inv_mul_cancel₀ (by positivity)

def A (i : n) (s : Sample n t) : GL n ℝ :=
  ((isUnit_iff_isUnit_det _).mpr (show IsUnit (mat i s).det from by rw [det]; simp)).unit

theorem abdet_A (i : n) (s : Sample n t) : abdet (A i s) = 1 := by
  change |(mat i s).det| = 1
  rw [det, abs_one]

private theorem raw_bounds {i : n} {s : Sample n t} {v : n → ℝ} {D : ℝ} (h : ‖raw i s *ᵥ v‖ ≤ D)
    : |r s ⬝ᵥ v| ≤ 2 * D ∧ ‖v‖ ≤ (2 * Fintype.card n + 2) * D := by
  have D0 := (norm_nonneg _).trans h
  rw [pi_norm_le_iff_of_nonneg D0] at h
  simp only [mulVec, raw, Real.norm_eq_abs] at h
  have N0 := N_ge (n := n) t
  have off j (ne : j ≠ i) : |v j| ≤ D := by
    have a := h j
    rw [updateRow_ne ne] at a
    rwa [← one_mulVec v]
  have dot : |r s ⬝ᵥ v| ≤ 2 * D := by
    have a := h i
    rw [updateRow_self, smul_dotProduct, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos (by linarith) (r_pos ..)), div_mul_eq_mul_div, div_le_iff₀ (r_pos ..)]
      at a
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one N0)
    exact a.trans ((mul_le_mul_of_nonneg_left (r_upper ..) D0).trans_eq (by ring))

  refine ⟨dot, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro j
  rw [Real.norm_eq_abs]
  by_cases ne : j ≠ i
  · exact (off _ ne).trans
      (le_mul_of_one_le_left D0 (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]))
  obtain rfl : i = j := (not_ne_iff.mp ne).symm
  let S := Finset.univ.erase i
  have est : |∑ k ∈ S, r s k * v k| ≤ Fintype.card n * (2 * r s i * D) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_card_nsmul _ _ (2 * r s i * D) ?_).trans
    · rw [nsmul_eq_mul]
      gcongr
      · exact mul_nonneg (mul_nonneg (by norm_num) (r_pos ..).le) D0
      · exact Finset.card_le_univ _
    · intro k hk
      rw [abs_mul, abs_of_pos (r_pos ..)]
      exact mul_le_mul ((r_upper ..).trans (by gcongr; exact r_lower ..))
        (off _ (Finset.mem_erase.mp hk).1) (abs_nonneg _) (by have := r_pos s i; positivity)
  apply le_of_mul_le_mul_left _ (r_pos s i)
  rw [← abs_of_pos (r_pos s i), ← abs_mul, abs_of_pos (r_pos ..)]
  unfold dotProduct at dot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at dot
  apply abs_le.mpr
  have big := mul_le_mul_of_nonneg_right (N0.trans (r_lower s i)) D0
  rw [abs_le] at dot est
  unfold S at est
  constructor <;> linarith

variable [Nonempty n]

private theorem short_vector
    {i : n} {s : Sample n t} {g : GL n ℝ} {δ : ℝ} (δ0 : 0 < δ) (bad : thick (A i s * g) < δ ^ 2)
    : ∃ x : n → ℤ, Prim x ∧
        let v := g.val *ᵥ zv x
        let D := (t + 1 : ℝ) * δ
        |r s ⬝ᵥ v| ≤ 2 * D ∧ ‖v‖ ≤ (2 * Fintype.card n + 2) * D := by
  obtain ⟨x, px, e⟩ := exists_prim_min (gram (A i s * g))
  refine ⟨x, px, ?_⟩
  let v := g.val *ᵥ zv x
  let T : ℝ := t + 1
  have T0 : 0 < T := by unfold T; positivity
  apply raw_bounds
  unfold thick at bad
  rw [← e, eval_gram] at bad
  have a := le_of_sq_le_sq ((sup_sq_le_dot _).trans bad.le) δ0.le
  rw [Units.val_mul, ← mulVec_mulVec] at a
  change ‖(T⁻¹ • raw i s) *ᵥ v‖ ≤ _ at a
  rwa [smul_mulVec, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0, inv_mul_le_iff₀ T0] at a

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
  let first := sInf {a : Fin (N n t) | |r (update s j a) ⬝ᵥ v| ≤ 2 * D}
  (s j).val - (first.val : ℤ) + 1

/-- At a largest coordinate of `v`, each step changes the dot product by `‖v‖`
in absolute value. The two admissible dot products differ by at most `4 * D`. -/
private theorem offset_bound {D : ℝ} {v : n → ℝ} {j : n} {s : Sample n t}
    (hj : |v j| = ‖v‖) (h : |r s ⬝ᵥ v| ≤ 2 * D) :
    0 < offset D v j s ∧ (offset D v j s : ℝ) * ‖v‖ ≤ 4 * D + ‖v‖ := by
  let entries := {a : Fin (N n t) | |r (update s j a) ⬝ᵥ v| ≤ 2 * D}
  have mem : s j ∈ entries := by simpa [entries] using h
  let a := sInf entries
  have le : a.val ≤ (s j).val := Fin.le_def.mp (sInf_le mem)
  have bound : |r (update s j a) ⬝ᵥ v| ≤ 2 * D := csInf_mem (show entries.Nonempty from ⟨_, mem⟩)
  rw [show offset D v j s = ((s j).val : ℤ) - a.val + 1 from rfl]
  constructor
  · omega
  have diff : |r s ⬝ᵥ v - r (update s j a) ⬝ᵥ v| ≤ 4 * D :=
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

def Bad (g : GL n ℝ) (δ : ℝ) (i : n) (t : ℕ) : Set (Sample n t) := {s | thick (A i s * g) < δ^2}

theorem counting (g : GL n ℝ) {δ : ℝ} (δ0 : 0 < δ) (i : n) (t : ℕ)
    : Nat.card (Bad g δ i t) * N n t
      ≤ Nat.card (Sample n t) * Nat.card (ballPts g ((2 * Fintype.card n + 6) * δ * (t + 1))) := by
  let P := ballPts g ((2 * Fintype.card n + 6) * δ * (t + 1))
  have : Finite P := finite_ballPts ..
  choose x p short using fun s : Bad g δ i t => short_vector δ0 s.property
  choose j mj using max_coord (n := n)
  let D := (t + 1 : ℝ) * δ
  let v s := g.val *ᵥ zv (x s)
  let d s := offset D (v s) (j (v s)) s.val
  -- Store the overwritten entry as a positive multiple of the primitive vector.
  have bounds s : 0 < d s ∧ (d s : ℝ) * ‖v s‖ ≤ 4 * D + ‖v s‖ :=
    offset_bound (mj _) (short s).1
  have mem (s) : d s • x s ∈ P := by
    change ‖g.val *ᵥ zv (d s • x s)‖ ≤ _
    rw [zv_zsmul, mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Int.cast_pos.mpr (bounds s).1)]
    apply (bounds s).2.trans
    have norm : ‖v s‖ ≤ (2 * Fintype.card n + 2) * D := (short s).2
    unfold D at norm ⊢
    linarith only [norm]
  let f : Bad g δ i t × Fin (N n t) → Sample n t × P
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

theorem rarely {g : GL n ℝ} (hg : g ∈ band) (i : n)
    : ∀ᶠ t in atTop,
        (Nat.card (Bad g (threshold (Fintype.card n)) i t) : ℝ) ≤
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
  exact counting g δ0 i t

end Blow
end OAI.NumberTheory.RankCircuits.Frames
