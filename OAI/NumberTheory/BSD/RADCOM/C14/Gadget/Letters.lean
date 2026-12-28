/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Param
public import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# The letter calculations for the collision

The fresh letter is the detector digit itself. The kick by e translates
packet digits cyclically by the digit times e. Multiples of this permutation
supply all the rays in the readout. Away from the common digit margin,
the dot products change by exactly the desired translation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.Information
open scoped Real

def Safe {n : ℕ} (b : ℕ) (z : ZMod n) : Prop :=
  b ≤ z.val ∧ z.val + b < n

theorem Safe.val_add {n b : ℕ} [NeZero n] {z : ZMod n} (h : Safe b z)
    {c : ℤ} (hc : |c| ≤ b) : ((z + c).val : ℤ) = z.val + c := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast z.val, ← Int.cast_add]
  rw [ZMod.val_intCast]
  rcases h with ⟨h₁,h₂⟩
  rw [abs_le] at hc
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem prob_margin {n : ℕ} [NeZero n] (b : ℕ) :
    prob (fun z : ZMod n => ¬ Safe b z) ≤ (2 * b : ℝ) / n := by
  have cover (g : Fin b → ZMod n) :
      prob (fun z => ∃ i, z = g i) ≤ (b : ℝ) / n := by
    refine (prob_exists (fun i z => z = g i)).trans ?_
    change ∑ i, mass (fun z => z) (g i) ≤ _
    simp [mass_id, Nat.card_eq_fintype_card, ZMod.card, div_eq_mul_inv]
  refine le_trans (prob_mono ?_) ((prob_or _ _).trans ((add_le_add
    (cover (fun i => i.val)) (cover (fun i => (n-1-i.val : ℕ)))).trans_eq (by ring)))
  intro z h
  have := z.val_lt
  unfold Safe at h
  by_cases hz : z.val < b
  · exact Or.inl ⟨⟨_, hz⟩, z.natCast_zmod_val.symm⟩
  · refine Or.inr ⟨⟨n-1-z.val, by omega⟩, ?_⟩
    dsimp
    rw [show n-1-(n-1-z.val) = z.val by omega, ZMod.natCast_zmod_val]

abbrev Dir (p : Param) := Fin p.d → ℤ
abbrev Index (p : Param) := Fin p.d → Fin 2
abbrev Word (p : Param) (G : Type) (B : ℕ) := p.Pkt G × ZMod B

variable {p : Param} {α G : Type}

def bits (i : Index p) : Dir p := fun k => (i k).val

theorem bits_bound (i : Index p) (k) : |bits i k| ≤ 1 := by
  rw [bits, abs_le]
  omega

theorem bits_edge {i j : Index p} (h : i ≠ j) : IsEdge (bits i - bits j) := by
  refine ⟨fun k => ?_, sub_ne_zero.mpr fun hh => h (funext fun k => Fin.ext ?_)⟩
  · rw [Pi.sub_apply, bits, bits, abs_le]
    omega
  · exact Int.ofNat_inj.mp (congrFun hh k)

/-- The packet dimension is `d = X ^ 10000 = P ^ 100`. -/
theorem d_real_P (p : Param) : (p.d : ℝ) = p.P ^ 100 := by
  rw [p.d_real, Param.P, ← pow_mul]

/-- The digit modulus is `W = X ^ 6000100 = P ^ 60001`. -/
theorem W_real_P (p : Param) : (p.W : ℝ) = p.P ^ 60001 := by
  rw [p.W_real, Param.P, ← pow_mul]

theorem logIndex (p : Param) :
    Real.log (Fintype.card (Index p)) ∈ Set.Icc (p.P^95) (p.P^105) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, d_real_P]
  -- `1 / 2 = 1 - 2⁻¹ ≤ log 2 ≤ 2 - 1 = 1`.
  have lo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h := pow_nonneg p.P_pos.le 100
  constructor
  · -- `P ^ 95 ≤ P ^ 100 / 2 ≤ P ^ 100 * log 2`, using `2 * P ^ 95 ≤ P ^ 100`.
    have := p.mul_P_pow_le (c := 2) (a := 95) (b := 100) (by norm_num) (by norm_num)
    calc p.P ^ 95 ≤ p.P ^ 100 * (1 - 2⁻¹) := by linarith
      _ ≤ p.P ^ 100 * Real.log 2 := mul_le_mul_of_nonneg_left lo h
  · -- `P ^ 100 * log 2 ≤ P ^ 100 ≤ P ^ 105`.
    calc p.P ^ 100 * Real.log 2 ≤ p.P ^ 100 * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) h
      _ ≤ p.P ^ 105 := by
          rw [mul_one]; exact pow_le_pow_right₀ p.one_lt_P.le (by norm_num)

def shiftVec (e : Dir p) (c : ℤ) : p.Digits :=
  fun k => (c * e k : ℤ)

def Interior (x : p.Digits) : Prop := ∀ k, Safe (p.Pn ^ 4) (x k)

theorem prob_edge (p : Param) :
    prob (fun x : p.Digits => ¬ Interior x) ≤ 1 / p.P ^ 59000 := by
  simp only [Interior, not_forall]
  refine (prob_exists _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((2 * (p.Pn ^ 4 : ℕ) : ℝ) / p.W) ?_) ?_
  · intro k _
    have h : Uniform (fun x : p.Digits => x k) :=
      (uniform_fst _ _).comp (uniform_equiv (Equiv.piSplitAt k _))
    exact (h.prob_comp (fun z => ¬Safe (p.Pn ^ 4) z)).le.trans (prob_margin _)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, d_real_P, p.Pn_real,
      W_real_P]
    -- `P ^ 100 * (2 * P ^ 4 / P ^ 60001) = 2 / P ^ 59897 ≤ 1 / P ^ 59000`.
    calc p.P ^ 100 * (2 * p.P ^ 4 / p.P ^ 60001) = 2 / p.P ^ 59897 := by
          field_simp [p.P_pos.ne']
      _ ≤ 1 / p.P ^ 59000 := p.div_P_pow_le (by norm_num) (by norm_num)

theorem Interior.dot [AddCommGroup G] {x : p.Digits} (hx : Interior x)
    {e : Dir p} (he : ∀ k, |e k| ≤ 1)
    {c : ℤ} (hc : |c| ≤ (p.Pn ^ 4 : ℕ)) (r : p.Labels G) :
    p.dotX (x + shiftVec e c) r = p.dotX x r + c • p.dotE e r := by
  unfold Param.dotX Param.dotE
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  dsimp only
  rw [Pi.add_apply, shiftVec, (hx k).val_add, add_smul, mul_smul]
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul hc (he k) (abs_nonneg _) (by positivity)

variable {B : ℕ}

def kick (G : Type) (e : Dir p) : Equiv.Perm (Word p G B) where
  toFun w := ((w.1.1 + shiftVec e w.2.val, w.1.2), w.2)
  invFun w := ((w.1.1 - shiftVec e w.2.val, w.1.2), w.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem kick_add (G : Type) (e f : Dir p) :
    kick (B := B) G (e + f) = (kick G f).trans (kick G e) := by
  ext <;> simp [kick, shiftVec]
  ring

theorem kick_mul (e : Dir p) (k : ℤ) (w : Word p G B) :
    (kick G (k • e) w).1.1 = w.1.1 + shiftVec e (w.2.val * k) := by
  ext i; simp [kick, shiftVec, mul_assoc]

theorem prob_edge_le [Finite α] [Nonempty α] {x : α → p.Digits} (hx : Uniform x)
    {P : α → Prop} (h : ∀ a, Interior (x a) → ¬P a) :
    prob P ≤ 1 / p.P ^ 59000 :=
  (prob_mono (fun a => mt (h a) ∘ not_not.mpr)).trans
    ((hx.prob_comp (fun z => ¬ Interior z)).le.trans (prob_edge p))

variable [AddCommGroup G]

def dirty (e : Dir p) (r : p.Labels G) (k : ℤ) (w : Word p G B) : G :=
  w.1.2 + (p.dotX (kick G (k • e) w).1.1 r - p.dotX w.1.1 r - (w.2.val * k) • p.dotE e r)

variable [Finite G] [NeZero B]

theorem uniform_dirty (e : Dir p) (r : p.Labels G) (k : ℤ) :
    Uniform (dirty (B := B) e r k) := by
  apply uniform_of_left; intro a
  apply uniform_of_right; intro x
  exact uniform_equiv (Equiv.addRight
    (p.dotX (x + shiftVec (k • e) a.val) r - p.dotX x r - (a.val * k) • p.dotE e r))

theorem dirty_rare {e : Dir p} (he : IsEdge e) (r : p.Labels G)
    (hb : B ≤ p.Pn) {k : ℤ} (hk : |k| ≤ p.Pn) :
    prob (fun w : Word p G B => dirty e r k w ≠ w.1.2) ≤ 1 / p.P ^ 59000 := by
  apply prob_edge_le ((uniform_fst _ _).comp (uniform_fst _ _))
  intro w interior
  have small : |(w.2.val : ℤ) * k| ≤ (p.Pn ^ 4 : ℕ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hv : (w.2.val : ℤ) ≤ p.Pn := by exact_mod_cast w.2.val_lt.le.trans hb
    refine (mul_le_mul hv hk (abs_nonneg _) (by positivity)).trans ?_
    exact_mod_cast (show p.Pn * p.Pn ≤ p.Pn ^ 4 by
      rw [← sq]; exact Nat.pow_le_pow_right p.Pn_pos (by decide))
  rw [dirty, kick_mul, interior.dot he.1 small, add_sub_cancel_left, sub_self, add_zero]
  exact not_not.mpr rfl

def label (r : p.Labels G) (u : p.Pkt G) : G := u.2 + p.dotX u.1 r

theorem uniform_label (r : p.Labels G) : Uniform (label r) :=
  uniform_of_right _ fun x => uniform_equiv (Equiv.addRight (p.dotX x r))

variable (r : p.Labels G)

def joint (r : p.Labels G) (w : Word p G B) : G × ZMod B := (label r w.1, w.2)

def shearZ (B : ℕ) (c : G) : Equiv.Perm (G × ZMod B) where
  toFun a := (a.1 + (a.2.val : ℤ) • c, a.2)
  invFun a := (a.1 - (a.2.val : ℤ) • c, a.2)
  left_inv _ := by simp
  right_inv _ := by simp

omit [Finite G] in
theorem kick_label (hb : B ≤ p.Pn) (i : Index p) {w : Word p G B} (hw : Interior w.1.1) :
    label r (kick G (bits i) w).1 =
      label r w.1 + (w.2.val : ℤ) • p.dotE (bits i) r := by
  change w.1.2 + p.dotX (w.1.1 + shiftVec (bits i) _) r = _
  rw [hw.dot (bits_bound i), label, add_assoc]
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast w.2.val_lt.le.trans (hb.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _))

omit [Finite G] in
theorem kick_joint (hb : B ≤ p.Pn) (i : Index p) {w : Word p G B} (hw : Interior w.1.1) :
    joint r (kick G (bits i) w) = shearZ B (p.dotE (bits i) r) (joint r w) :=
  Prod.ext (kick_label r hb i hw) rfl

end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
