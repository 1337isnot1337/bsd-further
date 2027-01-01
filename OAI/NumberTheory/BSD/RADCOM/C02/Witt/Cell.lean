/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Length
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Rows

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length

variable (p : Nat.Primes)

/-- Scalar target at precision k and depth a. -/
abbrev Cell (k : ℕ) (a : ℝ) := Ainf p ⧸ rect p k a

/-- Reduction to rectangle. -/
def cell (k : ℕ) (a : ℝ) : Ainf p →ₗ[Ainf p] Cell p k a := (rect p k a).mkQ

variable {p} {k l : ℕ} {a b : ℝ} {t : Prop}

lemma cell_surj : Function.Surjective (cell p k a) :=
  Submodule.mkQ_surjective _

lemma cell_eq_zero {x : Ainf p} :
    cell p k a x = 0 ↔ W.Deep k a x :=
  Ideal.Quotient.eq_zero_iff_mem

lemma cell_ker :
    LinearMap.ker (cell p k a) = rect p k a :=
  Submodule.ker_mkQ _

lemma cell_mul (x y : Ainf p) :
    cell p k a (x * y) = x • cell p k a y :=
  (cell p k a).map_smul x y

lemma deep_kill {x : Ainf p} (hx : W.Deep k a x) (y : Cell p k a) :
    x • y = 0 := by
  obtain ⟨z,rfl⟩ := cell_surj y
  rw [← cell_mul, cell_eq_zero]
  exact hx.mul_right _

lemma rect_mono (hl : l ≤ k) (hb : b ≤ a) :
    rect p k a ≤ rect p l b :=
  fun _ hx => (W.Deep.shorten hx hl).mono hb

def cellDown (p : Nat.Primes) (hl : l ≤ k) (hb : b ≤ a) : Cell p k a →ₗ[Ainf p] Cell p l b :=
  (rect p k a).liftQ (cell p l b) (by rw [cell_ker]; exact rect_mono hl hb)

lemma cellDown_cell (hl : l ≤ k) (hb : b ≤ a) (x : Ainf p) :
    cellDown p hl hb (cell p k a x) = cell p l b x :=
  rfl

lemma cellDown_surj (p : Nat.Primes) (hl : l ≤ k) (hb : b ≤ a) :
    Function.Surjective (cellDown p hl hb) := by
  intro y
  obtain ⟨x,rfl⟩ := cell_surj y
  exact ⟨_, cellDown_cell hl hb x⟩

/-- The head alone keeps the first digit's depth at every precision. -/
lemma deep_head {x : Ainf p} (h : W.Deep 1 a x) (k : ℕ) :
    W.Deep k a (W.head x) :=
  (W.head_teich x).deep (deep_one_iff.mp h) k

lemma rect_nonpos (h : a ≤ 0) : rect p k a = ⊤ :=
  top_unique (fun _ _ => W.deep_nonpos h)

lemma rect_zero : rect p 0 a = ⊤ :=
  top_unique (fun _ _ => W.deep_empty)

lemma rect_basic :
    Basic (rect p 1 a) ⊤ a 1 where
  le := le_top
  mem := trivial
  gen y _ := ⟨y, by rw [smul_eq_mul, mul_one, sub_self]; exact W.deep_zero⟩
  ann r := by rw [smul_eq_mul, mul_one]; exact mem_rect

lemma rect_exact (p : Nat.Primes) (a : ℝ) (k : ℕ) :
    let f : Module.End (Ainf p) (Ainf p) := LinearMap.mulLeft _ (p.val : Ainf p)
    Submodule.comap f (rect p (k + 1) a) = rect p k a ∧
      rect p (k + 1) a ⊔ LinearMap.range f = rect p 1 a := by
  constructor
  · exact Submodule.ext fun _ => W.deep_p_mul
  · refine le_antisymm (sup_le (rect_mono (Nat.succ_pos k) le_rfl) ?_) ?_
    · rintro _ ⟨x, rfl⟩
      exact deep_one_p.mul_right x
    · intro y hy
      obtain ⟨x, hx⟩ := W.head_dvd y
      refine Submodule.mem_sup.mpr ⟨W.head y, deep_head hy _, _, ⟨x, rfl⟩, ?_⟩
      rw [LinearMap.mulLeft_apply, ← hx, add_comm, sub_add_cancel]

/-- Multiplication by p^m identifies the first n digits with the block after m digits. -/
theorem rect_blocks (p : Nat.Primes) (a : ℝ) (m n : ℕ) :
    let K : ℕ → Submodule (Ainf p) (Ainf p) := fun k => rect p k a
    let f : Module.End (Ainf p) (Ainf p) := LinearMap.mulLeft _ (p.val : Ainf p)
    (K (n + m)).comap (f ^ m) = K n ∧ K (n + m) ⊔ LinearMap.range (f ^ m) = K m :=
  (exact_powers_iff (fun k => rect p k a) (LinearMap.mulLeft _ (p.val : Ainf p))
    (fun _ _ h => rect_mono h le_rfl) rect_zero).mp (rect_exact p a) m n

@[no_expose]
def rectStep (p : Nat.Primes) (k : ℕ) (a : ℝ)
    : Link (rect p k a) ⊤ (rect p (k + 1) a) (rect p 1 a) :=
  Link.of_comap_sup _ (rect_exact p a k)

lemma rect_chain (k : ℕ) (ha : t → Attain p a) :
    Chain t (rect p k a) ⊤ (k * max a 0) := by
  rcases le_total a 0 with h|h
  · rw [rect_nonpos h, max_eq_right h, mul_zero]
    exact .refl
  rw [max_eq_left h]
  exact Chain.of_exact (fun n => rect p n a) _ rect_zero (rect_exact p a)
    (rect_basic.layer h ha).chain k

lemma cell_chain (k : ℕ) (ha : t → Attain p a) :
    Chain t (⊥ : Submodule (Ainf p) (Cell p k a)) ⊤ (k * max a 0) := by
  apply (Link.ker _ cell_surj).chain
  rw [cell_ker]
  exact rect_chain k ha

lemma cell_sized :
    Sized (⊥ : Submodule (Ainf p) (Cell p k a)) ⊤ :=
  (cell_chain k False.elim).sized

lemma cell_len :
    colength (⊥ : Submodule (Ainf p) (Cell p k a)) = k * max a 0 :=
  (cell_chain k False.elim).len_eq

lemma cell_tight (ha : Attain p a) :
    Tight (⊥ : Submodule (Ainf p) (Cell p k a)) ⊤ :=
  (cell_chain k (fun _ => ha)).tight

lemma cell_gap (p : Nat.Primes) (k : ℕ) (hab : a ≤ b) :
    len ⊥ (LinearMap.ker (cellDown p (le_refl k) hab)) ≤ k * (b - a) := by
  rw [← cell_sized.colength_sub bot_le, cell_len]
  have h :
      colength (LinearMap.ker (cellDown p (le_refl k) hab)) = k * max a 0 := by
    rw [← cell_len (p := p)]
    exact (Link.ker _ (cellDown_surj p _ hab)).len_eq_of_right cell_sized
  rw [h, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [sub_le_iff_le_add, add_max, sub_add_cancel, add_zero]
  exact max_le_max le_rfl (sub_nonneg.mpr hab)

/-! ## Deep coefficients and annihilators in a rectangle -/

section

variable {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]

lemma deep_p_pow_mul (l k : ℕ) (x : W p B) :
    W.Deep (l + k) a ((p.val : W p B) ^ l * x) ↔ W.Deep k a x := by
  induction l with
  | zero => rw [zero_add, pow_zero, one_mul]
  | succ l ih => rw [Nat.succ_add, pow_succ', mul_assoc, W.deep_p_mul, ih]

lemma dvd_of_all_deep {x : W p B} (h : ∀ a, W.Deep k a x) :
    (p.val : W p B) ^ k ∣ x := by
  induction k generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    have hd : (p.val : W p B) ∣ x := by
      rw [← W.head_eq_zero]
      apply (W.head_teich x).eq_zero_of_ghost 0
      by_contra hne
      let u := ‖W.ghost 0 (W.head x)‖
      have hu : 0 < u := norm_pos_iff.mpr hne
      have hle : u ≤ Real.exp (- -Real.log (u/2)) :=
        (W.deep_succ.mp (h _)).1
      rw [neg_neg, Real.exp_log (half_pos hu)] at hle
      exact hle.not_gt (half_lt_self hu)
    obtain ⟨y,rfl⟩ := hd
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih fun a => W.deep_p_mul.mp (h a))

end

lemma cell_kill_p (y : Cell p k a) :
    (p.val : Ainf p) ^ k • y = 0 :=
  deep_kill (W.deep_of_p_pow_dvd (dvd_refl _)) y

lemma cell_kill_theta (ha : Attain p a) (y : Cell p k a) :
    theta p a • y = 0 :=
  deep_kill ha.deep y

/-- The p^l-torsion consists of the images of multiples of p^(k-l).
For l ≥ k the exponent is zero and the whole cell is killed. -/
lemma cell_torsion_iff {y : Cell p k a} :
    (p.val : Ainf p) ^ l • y = 0 ↔
      ∃ x : Ainf p, cell p k a ((p.val : Ainf p) ^ (k - l) * x) = y := by
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := cell_surj y
    rcases le_or_gt l k with hl | hl
    · rw [← cell_mul, cell_eq_zero] at hy
      have hd : W.Deep (k - l) a z := by
        apply (deep_p_pow_mul l (k - l) z).mp
        rwa [Nat.add_sub_of_le hl]
      -- Subtract a lift that vanishes in the full cell.
      obtain ⟨w, hw, x, hx⟩ := W.deep_lift_iff.mp hd
      exact ⟨x, by rw [← hx, map_sub, cell_eq_zero.mpr (hw k), sub_zero]⟩
    · exact ⟨z, by rw [Nat.sub_eq_zero_of_le hl.le, pow_zero, one_mul]⟩
  · rintro ⟨x, rfl⟩
    have hk : k ≤ l + (k - l) := by omega
    obtain ⟨z, hz⟩ := pow_dvd_pow (p.val : Ainf p) hk
    rw [cell_mul, ← mul_smul, ← pow_add, hz, mul_comm, mul_smul, cell_kill_p, smul_zero]

/-- If killed by p^l, lift visibly divisible by p^(k-l). -/
lemma cell_lift_p (ha : Attain p a) (hl : l ≤ k) {y : Cell p k a}
    (hy : (p.val : Ainf p) ^ l • y = 0) :
    ∃ x : Ainf p, cell p k a ((p.val : Ainf p) ^ (k-l) * x) = y :=
  -- Retain the named arguments for callers of the earlier lemma.
  let _ := ha
  let _ := hl
  cell_torsion_iff.mp hy

/-- Embed a basic layer of shorter depth into a rectangle.
This is the annihilator calculation on the image of its generator. -/
lemma cell_layer (k : ℕ) (ha : Attain p a) (hb : Attain p b) (hba : b ≤ a) :
    ∃ y : Cell p (k + 1) a, ∀ r : Ainf p, r • y = 0 ↔ W.Deep 1 b r := by
  refine ⟨cell _ _ _ ((p.val : Ainf p) ^ k * theta p (a - b)), fun r => ?_⟩
  rw [← cell_mul, cell_eq_zero, mul_comm r, mul_assoc, deep_p_pow_mul,
    (ha.sub hb hba).deep_mul, sub_sub_cancel]

private lemma cell_correct (ha : Attain p a) (hb : Attain p b) (hba : b ≤ a)
    {e : Cell p (k + 1) a}
    (hp : (p.val : Ainf p) • e = 0) (he : theta p (a - b) • e = 0) :
    ∃ z : Cell p (k + 1) a, (p.val : Ainf p) • z = 0 ∧ theta p b • z = e := by
  have hp' : (p.val : Ainf p) ^ 1 • e = 0 := by rwa [pow_one]
  obtain ⟨x,hx⟩ := cell_torsion_iff.mp hp'
  rw [Nat.add_sub_cancel] at hx
  subst e
  rw [← cell_mul, cell_eq_zero, mul_left_comm, deep_p_pow_mul,
    (ha.sub hb hba).deep_mul, sub_sub_cancel] at he
  obtain ⟨z,w,rfl⟩ := hb.deep_factor he
  refine ⟨cell _ _ _ ((p.val : Ainf p) ^ k * z), ?_, ?_⟩
  · rw [← cell_mul, cell_eq_zero, ← mul_assoc, ← pow_succ']
    exact W.deep_of_p_pow_dvd (dvd_mul_right ..)
  · rw [← cell_mul, mul_left_comm, mul_add, map_add, eq_comm, add_eq_left, cell_eq_zero,
      ← mul_assoc, ← pow_add]
    exact W.deep_of_p_pow_dvd (dvd_mul_right ..)

/-- Solve two simultaneous multiplication equations under the
compatibilities arising in extension over a layer. -/
lemma cell_solve (ha : Attain p a) (hb : Attain p b) (hba : b ≤ a)
    {u v : Cell p (k + 1) a}
    (hu : (p.val : Ainf p) ^ k • u = 0)
    (hv : theta p (a - b) • v = 0)
    (he : (p.val : Ainf p) • v = theta p b • u) :
    ∃ y : Cell p (k + 1) a, (p.val : Ainf p) • y = u ∧ theta p b • y = v := by
  obtain ⟨x,hx⟩ := cell_torsion_iff.mp hu
  rw [Nat.add_sub_cancel_left, pow_one, cell_mul] at hx
  let e := v - theta p b • cell p (k + 1) a x
  have hp' : (p.val : Ainf p) • e = 0 := by
    unfold e
    rw [smul_sub, he, smul_comm (p.val : Ainf p), hx, sub_self]
  have he' : theta p (a - b) • e = 0 := by
    unfold e
    rw [smul_sub, hv, ← mul_smul, deep_kill (ha.deep.of_dvd (ha.assoc_sub hb hba).dvd), sub_self]
  obtain ⟨z,hzp,hze⟩ := cell_correct ha hb hba hp' he'
  exact ⟨z + cell p _ a x, by rw [smul_add, hzp, zero_add, hx],
    by rw [smul_add, hze]; exact sub_add_cancel ..⟩

end OAI.NumberTheory.BSD.RADCOM.Witt
