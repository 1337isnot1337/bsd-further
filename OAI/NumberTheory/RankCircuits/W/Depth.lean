/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.W.Adic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]

-- For scalar facts not involving A
local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)

/-- Tilt valuation at least h in the first digit. -/
@[expose]
def High (h : ℝ) (x : W p A) : Prop := ‖ghost 0 (head x)‖ ≤ exp (-h)

lemma qpow_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j := zpow_pos (q_pos p) _

lemma exists_bound (p : Nat.Primes) (h : ℝ) :
    ∃ j : ℤ, (p.val : ℝ)^j * h ≤ log p.val := by
  have ht := (inv_pow_tendsto p).mul_const h
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (log_pos p))).exists
  use -(n:ℤ)
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact hn.le

variable {x y : W p A} {k : ℕ} {h g : ℝ}

lemma IsTeich.ghost_norm (hx : IsTeich x)
    (hh : ‖W.ghost 0 x‖ = exp (-h)) (j : ℤ) :
    ‖W.ghost j x‖ = exp (-(q^j*h)) := by
  rw [hx.ghost_norm_rpow, hh, ← Real.exp_mul, neg_mul, mul_comm h]

lemma high_shift (j : ℤ) :
    High h x ↔ ‖ghost j (head x)‖ ≤ exp (-(q^j*h)) := by
  rw [High, (head_teich x).ghost_norm_rpow j, mul_comm _ h, ← neg_mul, Real.exp_mul,
    Real.rpow_le_rpow_iff (norm_nonneg _) (exp_pos _).le (qpow_pos p j)]

lemma high_ghost {j : ℤ} (hj : q^j*h ≤ log q) :
    High h x ↔ ‖ghost j x‖ ≤ exp (-(q^j*h)) := by
  rw [high_shift j]
  have h' : q⁻¹ ≤ exp (-(q^j*h)) := by
    simpa [exp_neg, exp_log (q_pos p)] using (exp_le_exp.mpr (neg_le_neg hj))
  have balls : Metric.closedBall (ghost j (head x)) (exp (-(q^j*h))) =
      Metric.closedBall (ghost j x) (exp (-(q^j*h))) := by
    apply IsUltrametricDist.closedBall_eq_of_mem
    rw [Metric.mem_closedBall, dist_eq_norm_sub]
    exact (ghost_head_le x j).trans h'
  simpa only [Metric.mem_closedBall, dist_zero_left] using Set.ext_iff.mp balls 0

lemma High.add (hx : High h x) (hy : High h y) : High h (x+y) := by
  obtain ⟨j,hj⟩ := exists_bound p h
  rw [high_ghost hj] at *
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma High.mul (hx : High h x) (hy : High g y) : High (h+g) (x*y) := by
  rw [High, head_mul, map_mul, neg_add, exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (exp_pos _).le)

lemma High.mono (hx : High h x) (hle : g ≤ h) : High g x :=
  hx.trans (exp_le_exp.mpr (neg_le_neg hle))

lemma deep_iff :
    Deep k h x ↔ ∀ i < k, High h (D^[i] x) := by
  constructor
  · intro hx i hi
    obtain ⟨j,hj⟩ := exists_bound p h
    exact (high_ghost hj).mpr (hx i hi j hj)
  · exact fun hx i hi _ hj => (high_ghost hj).mp (hx i hi)

end OAI.NumberTheory.RankCircuits.W

namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Coil
open OAI.NumberTheory.RankCircuits

variable {p : Nat.Primes} {k : ℕ} {c : ℝ}
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
local notation "q" => (p.val : ℝ)

@[expose] def ghosts (j : ℤ) (a : W p A) (n : ℕ) := W.ghost (j + n) a

lemma ghosts_eq_window (j : ℤ) (a : W p A) :
    ghosts j a = W.window j (W.seq a) :=
  funext fun n => W.ghost_eq (j + n) a

lemma step_ghosts (j : ℤ) (a : W p A) :
    step p (ghosts j a) = ghosts (j + 1) (W.D a) := by
  rw [ghosts_eq_window, ghosts_eq_window, W.step_window, W.seq_D]

lemma iter_ghosts (j : ℤ) (a : W p A) (n : ℕ) :
    (step p)^[n] (ghosts j a) 0 = W.ghost (j + n) (W.D^[n] a) := by
  have comm : Function.Semiconj (W.seq (p := p) (A := A)) W.D (W.delta p) := W.seq_D
  rw [ghosts_eq_window, W.iter_window, ← comm.iterate_right n, W.window, Nat.cast_zero,
    add_zero, W.ghost_eq]

lemma precise_ghosts {j : ℤ} {a : W p A}
    (hj : ∀ i : ℕ, i < k → q^(j+i) * c ≤ Real.log q) :
    Prec p Height k (q^j * c) (ghosts j a) ↔ W.Deep k c a := by
  rw [prec_steps,W.deep_iff]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [iter_ghosts,W.high_ghost (hj n hn), zpow_add₀ (W.q_pos p).ne', zpow_natCast,
    ← mul_assoc,mul_comm (q^n)]
  rfl

lemma ghosts_prec_zero (k : ℕ) (j : ℤ) (a : W p A) :
    Prec p Height k 0 (ghosts j a) := by
  rw [ghosts_eq_window]
  exact (W.valid_iff_windows p).mp (W.valid a k) j

end OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
variable {x y : W p A} {k : ℕ} {h g : ℝ}

local notation "pW" => (p.val : W p A)
local notation "q" => (p.val : ℝ)

variable (p) in
/-- Moving the start at least `k` places below a bound for the nonnegative
part of the height gives the logarithmic cutoff throughout the window. -/
private lemma eventually_window_bound (k : ℕ) (h : ℝ) :
    ∀ᶠ j : ℤ in atBot, ∀ i : ℕ, i < k → q ^ (j + i) * h ≤ log q := by
  obtain ⟨b, hb⟩ := exists_bound p (max h 0)
  filter_upwards [eventually_le_atBot (b - k)] with j hj
  intro i hi
  have hji : j + i ≤ b := by omega
  calc
    q ^ (j + i) * h ≤ q ^ (j + i) * max h 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (qpow_pos p _).le
    _ ≤ q ^ b * max h 0 :=
      mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (q_gt p).le hji) (le_max_right _ _)
    _ ≤ log q := hb

/-- At every real height, depth is scaled precision on all sufficiently
negative windows. Any one of these windows past the cutoff detects depth. -/
lemma deep_iff_windows :
    Deep k h x ↔ ∀ᶠ j : ℤ in atBot, Prec p Height k (q ^ j * h) (ghosts j x) := by
  have bound := eventually_window_bound p k h
  constructor
  · intro hx
    exact bound.mono fun _ hj => (precise_ghosts hj).mpr hx
  · intro hw
    obtain ⟨j, hj, hprec⟩ := (bound.and hw).exists
    exact (precise_ghosts hj).mp hprec

lemma deep_succ :
    Deep (k+1) h x ↔ High h x ∧ Deep k h (D x) := by
  simp only [deep_iff]
  constructor
  · exact fun hx => ⟨hx 0 (Nat.zero_lt_succ _), fun i hi => hx (i+1) (by omega)⟩
  · rintro ⟨a,b⟩ (_|i) hi
    · exact a
    · exact b i (by omega)

lemma deep_ghost {j : ℤ} (hj : q^j*h ≤ log q) :
    Deep k h x ↔ ∀ i < k, ‖ghost j (D^[i] x)‖ ≤ exp (-(q^j*h)) := by
  simp only [deep_iff, high_ghost hj]

@[simp] lemma deep_empty : Deep 0 h x := by simp [deep_iff]

lemma Deep.shorten (hx : Deep k h x) {m} (hm : m ≤ k) : Deep m h x :=
  fun i hi => hx i (lt_of_lt_of_le hi hm)

lemma Deep.prev (hx : Deep (k+1) h x) : Deep k h x := hx.shorten k.le_succ

lemma Deep.mono (hx : Deep k h x) (hle : g ≤ h) : Deep k g x :=
  deep_iff.mpr fun i hi => (deep_iff.mp hx i hi).mono hle

lemma deep_nonpos (hle : h ≤ 0) : Deep k h x :=
  deep_iff.mpr fun _ _ => (norm_ghost_le ..).trans
    (one_le_exp_iff.mpr (neg_nonneg.mpr hle))

lemma deep_closed : IsClosed {g | Deep k g x} := by
  simp only [deep_iff, High, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

lemma deep_of_lt (hx : ∀ g < h, Deep k g x) : Deep k h x :=
  deep_closed.mem_of_tendsto (f := id) (b := 𝓝[<] h) nhdsWithin_le_nhds
    (mem_of_superset self_mem_nhdsWithin fun _ => hx _)

lemma deep_phi (j : ℤ) :
    Deep k (q^j*h) (phi j x) ↔ Deep k h x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, D_phi, ih, High, head_phi, ghost_phi, zero_add,
      ← high_shift]

@[simp] lemma deep_zero : Deep k h (0 : W p A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, D_zero]
    exact ⟨by simp [High, (exp_pos _).le], ih⟩

/-- Basic closure of a family of tilted-depth predicates. -/
structure Filtered (F : ℝ → W p A → Prop) : Prop where
  zero (h : ℝ) : F h 0
  int (n : ℤ) : F 0 n
  add {h : ℝ} {x y : W p A} : F h x → F h y → F h (x + y)
  mul {h g : ℝ} {x y : W p A} : F h x → F g y → F (h + g) (x * y)
  phi {h : ℝ} {x : W p A} (j : ℤ) : F h x → F (q ^ j * h) (phi j x)

namespace Filtered
variable {F : ℝ → W p A → Prop} (f : Filtered F)
include f
lemma neg (hx : F h x) : F h (-x) := by simpa using f.mul (f.int (-1)) hx
lemma sub (hx : F h x) (hy : F h y) : F h (x-y) :=
  sub_eq_add_neg x y ▸ f.add hx (f.neg hy)

lemma sum {ι : Type*} {s : Finset ι} {z : ι → W p A} (hz : ∀ i ∈ s, F h (z i)) :
    F h (∑ i ∈ s, z i) :=
  Finset.sum_induction z _ (fun _ _ => f.add) (f.zero _) hz

lemma pow (hx : F h x) (n : ℕ) : F (n*h) (x^n) := by
  induction n with
  | zero => simpa using f.int 1
  | succ n ih => simpa [pow_succ,add_mul] using f.mul ih hx

lemma down {z} (hz : F (q*h) z) : F h (W.phi (-1) z) := by
  simpa [inv_mul_cancel_left₀ (q_pos p).ne'] using f.phi (-1) hz

lemma error_add (hx : F h x) (hy : F h y) :
    F h (D x + D y - D (x+y)) := by
  rw [D_add, sub_sub_cancel]
  apply f.down
  apply f.sum
  intro i hi
  have hz (n : ℕ) : F 0 n := by simpa using f.int n
  have hm := f.mul (f.pow hx i) (f.pow hy (p.val-i))
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at hm
  exact add_zero (q*h) ▸ f.mul hm (hz _)

end Filtered

lemma deep_filtered (k : ℕ) : Filtered (Deep k (p:=p) (A:=A)) where
  zero _ := deep_zero
  int _ := deep_nonpos le_rfl
  phi j := (deep_phi j).mpr
  add := by
    intro h x y hx hy
    apply deep_iff_windows.mpr
    filter_upwards [deep_iff_windows.mp hx, deep_iff_windows.mp hy] with j hxj hyj
    have hadd : ghosts j (x + y) = ghosts j x + ghosts j y :=
      funext fun _ => map_add _ _ _
    rw [hadd]
    exact (layers_deep.prec p k).add hxj hyj
  mul := by
    intro h g x y hx hy
    apply deep_iff_windows.mpr
    filter_upwards [deep_iff_windows.mp hx, deep_iff_windows.mp hy] with j hxj hyj
    have hmul : ghosts j (x * y) = ghosts j x * ghosts j y :=
      funext fun _ => map_mul _ _ _
    rw [hmul, mul_add]
    exact (layers_deep.prec p k).mul hxj hyj

lemma Deep.add (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x+y) :=
  (deep_filtered k).add hx hy
lemma Deep.neg (hx : Deep k h x) : Deep k h (-x) := (deep_filtered k).neg hx
lemma Deep.sub (hx : Deep k h x) (hy : Deep k h y) : Deep k h (x-y) :=
  (deep_filtered k).sub hx hy
lemma Deep.mul (hx : Deep k h x) (hy : Deep k g y) : Deep k (h+g) (x*y) :=
  (deep_filtered k).mul hx hy

lemma Deep.mul_right (hx : Deep k h x) (y) : Deep k h (x*y) := by
  simpa using hx.mul (deep_nonpos (x:=y) le_rfl)

lemma Deep.mul_left (hx : Deep k h x) (y) : Deep k h (y*x) :=
  mul_comm x y ▸ hx.mul_right y

lemma Deep.of_dvd (hx : Deep k h x) (hxy : x ∣ y) : Deep k h y := by
  obtain ⟨z,rfl⟩ := hxy
  exact hx.mul_right z

lemma deep_p_mul : Deep (k+1) h (pW*x) ↔ Deep k h x := by
  have step {x : W p A} {n} (hx : Deep n h x) : Deep n h (phi (-1) x ^ p.val) := by
    rw [← map_pow]
    exact (deep_filtered n).down ((deep_filtered n).pow hx _)
  have aux {x : W p A} {n} (hx : Deep n h x) : Deep (n+1) h (pW*x) := by
    refine deep_succ.mpr ⟨?_, ?_⟩
    · rw [High, head_eq_zero.mpr (dvd_mul_right ..), map_zero, norm_zero]; positivity
    rw [D_p_mul]
    exact hx.sub ((step hx).mul_left _)
  refine ⟨?_,aux⟩
  induction k with
  | zero => exact fun _ => deep_empty
  | succ k ih =>
    intro hx
    have hy := deep_succ.mp hx |>.2
    rw [D_p_mul] at hy
    have hd : pW ∣ pW ^ (p.val-1) :=
      dvd_pow_self _ (Nat.sub_pos_of_lt p.prop.one_lt).ne'
    have hz := aux (step (ih hx.prev))
    simpa only [sub_add_cancel] using hy.add (hz.of_dvd (mul_dvd_mul_right hd _))

lemma deep_of_p_pow_dvd (hx : pW^k ∣ x) : Deep k h x := by
  refine Deep.of_dvd ?_ hx
  clear hx
  induction k with
  | zero => simp
  | succ k ih => rwa [pow_succ', deep_p_mul]

lemma IsTeich.deep (hx : IsTeich x) (hh : ‖W.ghost 0 x‖ ≤ exp (-h)) (k : ℕ) :
    Deep k h x := by
  cases k with
  | zero => exact deep_empty
  | succ k =>
    rw [deep_succ, show D x = 0 from hx, and_iff_left deep_zero, High, hx.head]
    exact hh

lemma Deep.of_sub_dvd (hy : Deep k h y) (hd : pW ^ k ∣ x - y) : Deep k h x := by
  simpa only [sub_add_cancel] using (deep_of_p_pow_dvd hd).add hy

lemma deep_of_mem_teich_closure
    (hy : y ∈ AddSubmonoid.closure {t : W p A | IsTeich t ∧ ‖ghost 0 t‖ ≤ exp (-h)})
    (n : ℕ) : Deep n h y := by
  induction hy using AddSubmonoid.closure_induction with
  | mem t ht => exact IsTeich.deep ht.1 ht.2 n
  | zero => exact deep_zero
  | add _ _ _ _ hu hv => exact hu.add hv

/-- Modulo p^k, depth h is generated additively by the Teichmüller elements
of depth at least h. Multiplication by p is repeated addition in this closure. -/
lemma deep_iff_teich_sum :
    Deep k h x ↔ ∃ y ∈ AddSubmonoid.closure {t : W p A | IsTeich t ∧ ‖ghost 0 t‖ ≤ exp (-h)},
      pW ^ k ∣ x - y := by
  constructor
  · intro hx
    induction k generalizing x with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      have bound : ‖ghost 0 (head x)‖ ≤ exp (-h) := (deep_succ.mp hx).1
      obtain ⟨z, hz⟩ := head_dvd x
      have tail : Deep k h z := by
        rw [← deep_p_mul, ← hz]
        exact hx.sub ((head_teich x).deep bound _)
      obtain ⟨y, hy, hd⟩ := ih tail
      refine ⟨head x + pW * y, ?_, ?_⟩
      · apply add_mem
        · exact AddSubmonoid.subset_closure ⟨head_teich x, bound⟩
        rw [← nsmul_eq_mul]
        exact nsmul_mem hy p.val
      · rw [← sub_sub, hz, ← mul_sub, pow_succ']
        exact mul_dvd_mul_left _ hd
  · rintro ⟨y, hy, hd⟩
    exact (deep_of_mem_teich_closure hy k).of_sub_dvd hd

/-- A single representative has the same depth at every precision, even
when no scalar Teichmüller element attains h. -/
lemma deep_lift_iff :
    Deep k h x ↔ ∃ y : W p A, (∀ n, Deep n h y) ∧ pW ^ k ∣ x - y := by
  constructor
  · intro hx
    obtain ⟨y, hy, hd⟩ := deep_iff_teich_sum.mp hx
    exact ⟨y, deep_of_mem_teich_closure hy, hd⟩
  · rintro ⟨y, hy, hd⟩
    exact (hy k).of_sub_dvd hd

/-- An additive map preserves depth at fixed precision exactly when it
does so on the bounded Teichmüller generators. -/
lemma deep_apply_iff {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    (f : W p A →+ W p B) :
    (∀ x, Deep k h x → Deep k h (f x)) ↔
      ∀ t, IsTeich t → ‖ghost 0 t‖ ≤ exp (-h) → Deep k h (f t) := by
  constructor
  · intro hf t ht bound
    exact hf t (ht.deep bound k)
  · intro hf x hx
    obtain ⟨y, hy, z, hz⟩ := deep_iff_teich_sum.mp hx
    have image : Deep k h (f y) := by
      clear hz
      induction hy using AddSubmonoid.closure_induction with
      | mem t ht => exact hf t ht.1 ht.2
      | zero =>
        rw [map_zero]
        exact deep_zero
      | add u v _ _ hu hv =>
        rw [map_add]
        exact hu.add hv
    apply image.of_sub_dvd
    refine ⟨f z, ?_⟩
    rw [← map_sub, hz, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]

variable {t : Ainf p}

lemma deep_scalar_mul (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-g)) :
    Deep k h (scalar A t * x) ↔ Deep k (h-g) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [deep_succ, deep_succ, ht.scalar.D_mul, ih]
    apply and_congr _ .rfl
    rw [High, High, head_mul, ht.scalar.head, map_mul, ghost_scalar, ← Algebra.smul_def,
      norm_smul, hh, neg_sub, ← neg_sub_neg h g, exp_sub,
      le_div_iff₀' (exp_pos _)]

lemma deep_teich (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h (scalar A t) := by
  rw [← mul_one (scalar A t), deep_scalar_mul ht hh]
  exact deep_nonpos (by simp)

lemma deep_factor (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) (hx : Deep k h x) :
    ∃ z w, x = scalar A t * z + pW ^ k * w := by
  obtain ⟨y, hy, w, hw⟩ := deep_iff_teich_sum.mp hx
  have hd : scalar A t ∣ y := by
    clear hw
    induction hy using AddSubmonoid.closure_induction with
    | mem u hu =>
      obtain ⟨z, _, hz⟩ := teich_div ht hu.1 (hu.2.trans_eq hh.symm)
      exact ⟨z, hz⟩
    | zero => exact dvd_zero _
    | add _ _ _ _ hu hv => exact dvd_add hu hv
  obtain ⟨z, rfl⟩ := hd
  exact ⟨z, w, sub_eq_iff_eq_add'.mp hw⟩

lemma deep_ideal (ht : IsTeich t) (hh : ‖ghost 0 t‖ = exp (-h)) :
    Deep k h x ↔ x ∈ Ideal.span {scalar A t, pW ^ k} := by
  rw [Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨z,w,e⟩ := deep_factor ht hh h
    exact ⟨z,w,by rw [e]; ring⟩
  · rintro ⟨z,w,rfl⟩
    exact ((deep_teich ht hh).mul_left z).add (deep_of_p_pow_dvd (by simp))

lemma exists_teich_between (p : Nat.Primes) {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    ∃ c, a < c ∧ c < b ∧ ∃ t : Ainf p, IsTeich t ∧ ‖ghost 0 t‖ = exp (-c) := by
  let q' := (p.val : ℝ)
  have ht := (inv_pow_tendsto p).mul_const (log q')
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hb))).exists
  let j := -(n:ℤ)
  let d := q'^j * log q'
  have hd : 0 < d := mul_pos (qpow_pos p j) (log_pos p)
  have hl : d < b - a := by simpa [d, j, q'] using hn
  let m := ⌊a/d⌋₊ + 1
  have h1 : a < m*d := (div_lt_iff₀ hd).mp (by simpa [m] using Nat.lt_floor_add_one (a/d))
  have h2 : (m-1:ℝ)*d ≤ a := (le_div_iff₀ hd).mp (by
    simpa [m] using Nat.floor_le (div_nonneg ha hd.le))
  obtain ⟨ht,h⟩ := pflat_spec p
  refine ⟨m*d,h1,by linarith, phi j (pflat p)^m, (ht.phi j).power _, ?_⟩
  rw [map_pow, ghost_phi, zero_add, norm_pow,
    show -(m*d) = (m:ℝ) * -d by ring, exp_nat_mul]
  exact congrArg (· ^ m) (ht.ghost_norm (h := log q') (by
    rw [h, cp_norm_p, exp_neg, exp_log (q_pos p)]) j)

/-- Below the depth bound, a single Teichmüller scalar divides x modulo p^k.
For a negative lower bound we can take the scalar to be one. -/
lemma Deep.factor_lt (hx : Deep k h x) (hg : g < h) :
    ∃ c > g, ∃ t : Ainf p, IsTeich t ∧ ‖ghost 0 t‖ = exp (-c) ∧
      ∃ z w, x = scalar A t * z + pW ^ k * w := by
  rcases lt_or_ge g 0 with hneg | hnonneg
  · exact ⟨0, hneg, 1, IsTeich.one, by simp, x, 0, by simp⟩
  obtain ⟨c, hc, hch, t, ht, he⟩ := exists_teich_between p hnonneg hg
  exact ⟨c, hc, t, ht, he, deep_factor ht he (hx.mono hch.le)⟩

lemma Deep.apply {B : Type*} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
    (hx : Deep k h x) (f : W p A →+ W p B)
    (hf : ∀ t z, f (scalar A t * z) = scalar B t * f z) :
    Deep k h (f x) := by
  refine (deep_apply_iff f).mpr ?_ x hx
  intro u hu bound
  apply deep_of_lt
  intro g hg
  rcases le_or_gt g 0 with hg0 | hg0
  · exact deep_nonpos hg0
  obtain ⟨c, hc, hch, t, ht, he⟩ := exists_teich_between p hg0.le hg
  have hdiv : ‖ghost 0 u‖ ≤ ‖ghost 0 t‖ := by
    rw [he]
    exact bound.trans (exp_le_exp.mpr (neg_le_neg hch.le))
  obtain ⟨z, _, hz⟩ := teich_div ht hu hdiv
  rw [hz, hf]
  exact ((deep_teich ht he).mul_right _).mono hc.le

end OAI.NumberTheory.RankCircuits.W
