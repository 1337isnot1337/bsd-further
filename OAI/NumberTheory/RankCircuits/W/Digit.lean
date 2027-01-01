/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Interpolation
public import OAI.NumberTheory.RankCircuits.W.Shell
public import OAI.NumberTheory.RankCircuits.W.Xi

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

namespace W

variable {p : Nat.Primes}

private lemma D_int (p : Nat.Primes) (x : ℤ) :
    ∃ y : ℤ, D (x : Ainf p) = y ∧ p.val * y = x - x ^ p.val := by
  obtain ⟨y, hy⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self p.prop x)
  refine ⟨y,regular.left ?_,hy.symm⟩
  beta_reduce
  rw [D_spec,map_intCast]
  simpa using congrArg (Int.cast : ℤ → Ainf p) hy

lemma unit_int {x : ℤ} (hx : ¬(p.val:ℤ) ∣ x) : IsUnit (x : Ainf p) := by
  rw [unit_ghost _ 0, map_intCast, cp_norm_int_unit]
  exact hx

/-- Congruence modulo p^k is equivalent to agreement of all k digits
after reducing the arithmetic differentials modulo the maximal ideal. -/
lemma int_digits (p : Nat.Primes) (k : ℕ) (x y : ℤ) :
    (p.val : ℤ) ^ k ∣ x - y ↔
      ∀ i < k, ¬IsUnit (D^[i] (x : Ainf p) - D^[i] (y : Ainf p)) := by
  choose d hd spec using D_int p
  have cast : Function.Semiconj (Int.cast : ℤ → Ainf p) d D := fun z => (hd z).symm
  have hp : IsLeftRegular (p.val : ℤ) :=
    (IsRegular.of_ne_zero (by exact_mod_cast p.prop.ne_zero)).left
  have gain (n : ℕ) (v w : ℤ) (h : (p.val : ℤ) ^ (n + 1) ∣ v - w) :
      (p.val : ℤ) ^ (n + 2) ∣ (v - p.val * d v) - (w - p.val * d w) := by
    rw [spec, spec, sub_sub_cancel, sub_sub_cancel]
    exact dvd_pow_sub_pow_succ (p := p) ((dvd_pow_self _ n.succ_ne_zero).trans h) h
  rw [dvd_sub_iff_digits d hp gain]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [← cast.iterate_right i x, ← cast.iterate_right i y, ← Int.cast_sub,
    unit_ghost _ 0, map_intCast, cp_norm_int_unit, not_not]

/-- Separation of residues by δ iterates. -/
lemma digit_separate {x y : ℤ} {k : ℕ} (h : ¬x ≡ y [ZMOD (p.val:ℤ)^k]) :
    ∃ i < k, IsUnit (D^[i] (x:Ainf p) - D^[i] (y:Ainf p)) := by
  contrapose! h
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact (int_digits p k x y).mpr h

end W

namespace Spectrum

open W

variable {S : Scene} {p : Nat.Primes} {α : Type}

lemma Model.Symbol.wval_D {M : Model S (Cp p)} (x : M.Symbol α) (f) :
    x.wval (fun i => D (f i)) = D (x.wval f) := by
  apply regular.left
  beta_reduce
  rw [D_spec,phi_wval,← map_pow,← map_sub,← map_natCast x.wval,← map_mul]
  exact congrArg _ (funext fun i => by simp [D_spec])

lemma Model.Symbol.wval_iter {M : Model S (Cp p)} (x : M.Symbol α) (f) (i : ℕ) :
    x.wval (fun a => D^[i] (f a)) = D^[i] (x.wval f) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply',wval_D,ih]

/-- Every digit of a residue-class function lies in a filtered subring
containing the constants and the first k digits of the integer input. -/
lemma Model.Symbol.filtered_digit {M : Model S (Cp p)} [Finite α] (σ : M.Symbol α)
    {G : ℝ → W p M.A → Prop} (hg : Filtered G)
    (hc : ∀ r : Ainf p, G 0 (algebraMap (Ainf p) _ r)) {k : ℕ} (x : α → ℤ)
    (hx : ∀ l < k, G 0 (D^[l] (σ.wval (fun a => x a))))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (m : ℕ) :
    G 0 (D^[m] (σ.wval f)) := by
  let B : Subring (W p M.A) :=
    { carrier := {y | G 0 y}
      zero_mem' := hg.zero _
      one_mem' := by simpa using hg.int 1
      add_mem' := hg.add
      neg_mem' := hg.neg
      mul_mem' := fun ha hb => by simpa using hg.mul (h := 0) (g := 0) ha hb }
  rw [← σ.wval_iter]
  change (fun i => D^[m] (f i)) ∈ B.comap σ.wval.toRingHom
  refine interpolate (B.comap σ.wval.toRingHom) ?_ _ ?_
  · intro r
    change G 0 (σ.wval (algebraMap _ _ r))
    rw [AlgHom.commutes]
    exact hc r
  · intro i j h
    obtain ⟨l,hl,u⟩ := digit_separate
      (show ¬ x i ≡ x j [ZMOD (p.val:ℤ)^k] from fun e => h (congrArg _ (hf i j e)))
    refine ⟨fun a => D^[l] (x a : Ainf p), ?_, u⟩
    change G 0 (σ.wval _)
    rw [σ.wval_iter]
    exact hx l hl

namespace World

variable {w : World S p α} {F : Frame S} {d : ℝ} {k : ℕ}

/-- Integer digits slope readout on finite alphabets. -/
lemma finite_digit [Finite α] (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  rw [Model.slope_iff (hw.wval F f)]
  intro m _
  refine w.x.filtered_digit (w.M.slope_filtered F 1 d) ?_ x
    ((Model.slope_iff hx.forward).mp hx) f hf m
  intro r
  rw [w.M.algebraMap_apply]
  exact Model.slope_scalar r

lemma Forward.mapped_digit {β : Type} (hw : w.Forward) (f : α → β) :
    (w.map f).Forward := by
  intro F U h g v
  rw [proj_map]
  exact hw F U h g _

lemma slope_dvd (hw : w.Forward) (f : α → Ainf p) (hf : ∀ i, (p.val:Ainf p)^k ∣ f i) :
    w.M.Slope F k d 0 (w.x.wval f) := by
  refine ⟨hw.wval F f,?_⟩
  choose z hz using hf
  have e : f = (p.val:α → Ainf p)^k * z := funext fun i => by simpa using hz i
  intro U _ _ b _
  apply Model.deep_e
  rw [e,map_mul,map_pow,map_natCast]
  exact deep_of_p_pow_dvd (dvd_mul_right ..)

open Set
open scoped Pointwise

lemma slope_digit (hw : w.Forward) (x : α → ℤ)
    (hx : w.M.Slope F k d 0 (w.x.wval (fun a => x a)))
    (f : α → Ainf p) (hf : ∀ i j, x i ≡ x j [ZMOD (p.val:ℤ)^k] → f i = f j) (n : ℕ) :
    w.M.Slope F n d 0 (w.x.wval f) := by
  let r := (p.val:ℤ)^k
  have hr : 0 < r := pow_pos (by exact_mod_cast p.prop.pos) _
  let y : α → Ico 0 r := fun i => ⟨x i % r, Int.emod_nonneg _ hr.ne', Int.emod_lt_of_pos _ hr⟩
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff (f:=y) f).mp
    (fun i j h => hf i j (congrArg Subtype.val h))
  rw [← w.x.wval_map]
  apply finite_digit (k:=k) (hw.mapped_digit y) Subtype.val _ g _ n

  · change w.M.Slope _ _ _ _ ((w.x.map y).wval _)
    rw [Model.Symbol.wval_map]
    rw [← sub_add_cancel (w.x.wval _) (w.x.wval (fun i => x i))]
    apply Model.Slope.add _ hx
    rw [← map_sub]
    apply slope_dvd hw
    intro i
    have h : r ∣ (y i:ℤ) - x i := Int.modEq_iff_dvd.mp (Int.mod_modEq _ r).symm
    simpa [r] using map_dvd (Int.castRingHom (Ainf p)) h
  · intro i j h
    apply congrArg g
    apply Subtype.ext
    rwa [Int.ModEq,Int.emod_eq_of_lt i.prop.1 i.prop.2,Int.emod_eq_of_lt j.prop.1 j.prop.2] at h

lemma digit_readout (hw : w.Forward) (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ)
    (F : Frame S) {d} (hd : 0 ≤ d)
    (hx : w.Hit (.shell p F a ha k) 0 d (fun j => x j))
    (z : α → Bool) (hz : ∀ i j, x i ≡ x j [ZMOD (p.val : ℤ)^k] → z i = z j)
    (b : Band) :
    w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
      (F.slab_cell b)) ≤ Real.exp (-(d*b.a)) := by
  let f : α → Ainf p := fun j => if z j then 1 else 0
  have s := slope_digit hw x (hx.slope hw hd (fun _ _ => map_intCast ..)) f
    (fun i j h => by simp [f,hz i j h])

  have g := norm_le_of_deep (fun n => (s n).deep _ (F.slab_cell b)
    ⟨b.a,b.b,Subset.rfl⟩ (d*b.a) (fun q hq => by
      rw [zero_add,mul_comm]
      exact mul_le_mul_of_nonneg_right hq.1.le hd))
  rw [w.M.ghost_e F (F.slab_cell b),zpow_zero,one_smul,w.x.ghost_wval] at g
  simpa [N,Model.Symbol.eval,f,apply_ite] using g

end World
end Spectrum
end OAI.NumberTheory.RankCircuits
