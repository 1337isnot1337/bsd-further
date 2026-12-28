/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Code

/-!
# Algebraic interpolation paths; lowering from high degrees
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T k R : Type*} [Zero T] [Field k]

/--
Scalar tuple convention on the curve:
`x` and `y` denote the usual rational functions away from the origin;
as sections of weights 2 and 3 we set their values at the origin to 1.
`s` is the basic degree-one section.
-/
structure Base (T k : Type*) [Zero T] [Field k] where
  s : T → k
  x : T → k
  y : T → k
  s0 : s 0 = 0
  s1 : ∀ t, t ≠ 0 → s t = 1
  x0 : x 0 = 1
  y0 : y 0 = 1
  cubic : ∀ t, t ≠ 0 → y t ^ 2 = x t ^ 3 - x t
  /-- Either a branch point, or another point over this x. -/
  branches : ∀ t, t ≠ 0 → (y t = 0 ∧ 3 * x t ^ 2 - 1 ≠ 0) ∨ ∃ u, u ≠ 0 ∧ x t = x u ∧ y t ≠ y u
  rich : ∃ t u v, t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ x t = x u ∧ y t ≠ y u ∧ x t ≠ x v
  H : ℕ → Set (T → k)
  one_mem : 1 ∈ H 0
  s_mem : s ∈ H 1
  x_mem : x ∈ H 2
  y_mem : y ∈ H 3
  mul_mem {m n} {g h} : g ∈ H m → h ∈ H n → g * h ∈ H (m + n)
  boost
    : ∀ n,
      2 ≤ n
        → ∀ S : Finset T, ∃ D : Finset T,
          D.card = n ∧ Disjoint D S ∧ ∃ g ∈ H n, ∀ t, g t = 0 ↔ t ∈ D

variable [Ring R] [Algebra k R]

section
omit [Zero T]

def sm (g : T → k) (f : T → R) (t : T) := g t • f t

@[simp] lemma sm_apply (g : T → k) (f : T → R) (t : T) :
    sm g f t = g t • f t := rfl

@[simp] lemma sm_one (f : T → R) : sm (1 : T → k) f = f := by ext; simp

lemma sm_comm (g h : T → k) (f : T → R) :
    sm g (sm h f) = sm h (sm g f) := funext fun _ => smul_comm ..

lemma sm_act (g : T → k) (p : T → Rˣ) (f : T → R) :
    act p (sm g f) = sm g (act p f) := funext fun _ => mul_smul_comm ..

end

/-- Family of perfect codes in degrees from `b` on, stable by section multiplication. -/
structure High (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) : Prop where
  code {d} : b ≤ d → Code d (U d)
  mult {d n f g} : b ≤ d → f ∈ U d → g ∈ B.H n → sm g f ∈ U (d + n)

variable {B : Base T k} {b d : ℕ} {U : ℕ → Set (T → R)}

lemma High.stripped (P : High B b U) (p : T → Rˣ) :
    High B b (fun d => strip p (U d)) where
  code hd := (P.code hd).stripped p
  mult hd hf hg := by rw [mem_strip, sm_act]; exact P.mult hd hf hg

/--
Recover degree d by imposing membership after all scalar boosts into
the range of given degrees.
-/
def low (B : Base T k) (b : ℕ) (U : ℕ → Set (T → R)) (d : ℕ) : Set (T → R) :=
  {f | ∀ n, b ≤ d + n → ∀ g ∈ B.H n, sm g f ∈ U (d + n)}

lemma High.low_eq (P : High B b U) (hd : b ≤ d) :
    low B b U d = U d := by
  ext f
  constructor
  · intro h; simpa using h 0 hd 1 B.one_mem
  · intro h n _ g hg; exact P.mult hd h hg

lemma scancel {a : k} (ha : a ≠ 0) {x y : R} : a • x = a • y ↔ x = y :=
  ⟨fun h => by rw [← inv_smul_smul₀ ha x, h, inv_smul_smul₀ ha],
    fun h => by rw [h]⟩

/-- If a degree-`n` section vanishes at exactly `n` sites, division by it
takes codewords vanishing there from degree `d + n` to degree `d`, for `b ≤ d`. -/
lemma High.divide [Infinite T] (P : High B b U) (hd : b ≤ d)
    {n : ℕ} {D : Finset T} (hD : D.card = n)
    {g} (hg : g ∈ B.H n) (z : ∀ t, g t = 0 ↔ t ∈ D)
    {v} (hv : v ∈ U (d + n)) (van : ∀ t ∈ D, v t = 0) :
    ∃ w ∈ U d, v = sm g w := by
  -- Interpolate the quotient away from D. Multiplication restores the data on D too.
  obtain ⟨E, he, hc⟩ := D.finite_toSet.infinite_compl.exists_subset_card_eq d
  obtain ⟨w, hw, e⟩ := (P.code hd).onto hc (fun t => (g t)⁻¹ • v t)
  have disj : Disjoint E D := disjoint_left.mpr fun _ ht => he ht
  have size : (E ∪ D).card = d + n := by
    rw [card_union_of_disjoint disj, hc, hD]
  refine ⟨w, hw, (P.code (hd.trans (Nat.le_add_right d n))).ext hv (P.mult hd hw hg) size ?_⟩
  intro t ht
  rw [sm_apply]
  rcases mem_union.mp ht with h | h
  · rw [e t h, smul_inv_smul₀ ((z t).not.mpr (he h))]
  · rw [van t h, (z t).mpr h, zero_smul]

namespace LowAux

variable {S : Finset T}

/-- A section with finite zero set acts injectively on each high code. -/
private lemma cancel [Infinite T] (P : High B b U) (hd : b ≤ d)
    {g : T → k} {D : Finset T} (z : ∀ t, g t = 0 ↔ t ∈ D)
    {v w} (hv : v ∈ U d) (hw : w ∈ U d) (e : sm g v = sm g w) : v = w := by
  obtain ⟨E, he, hc⟩ := D.finite_toSet.infinite_compl.exists_subset_card_eq d
  exact (P.code hd).ext hv hw hc fun t ht =>
    (scancel ((z t).not.mpr (he ht))).mp (congrFun e t)

/-- Division by a section with exactly `m` zeros also works when only
the source degree `d + m` is in the given range. -/
private lemma divide_low [Infinite T] (P : High B b U) {m : ℕ} (hd : b ≤ d + m)
    {D : Finset T} (hD : D.card = m) {g} (hg : g ∈ B.H m) (z : ∀ t, g t = 0 ↔ t ∈ D)
    {v} (hv : v ∈ U (d + m)) (van : ∀ t ∈ D, v t = 0) :
    ∃ f ∈ low B b U d, v = sm g f := by
  -- Divide h v by g for every admissible multiplier h.
  have lift (n) (hn : b ≤ d + n) (h) (hh : h ∈ B.H n) :
      ∃ w ∈ U (d + n), sm h v = sm g w := by
    have mem := P.mult hd hv hh
    rw [add_right_comm] at mem
    apply P.divide hn hD hg z mem
    intro t ht
    rw [sm_apply, van t ht, smul_zero]
  -- At each site, all these quotients are multiples of a single value.
  have value (t : T) : ∃ x : R, ∀ n, b ≤ d + n → ∀ h ∈ B.H n,
      ∀ w ∈ U (d + n), sm h v = sm g w → w t = h t • x := by
    obtain ⟨_, _, disjoint, k, hk, zeros⟩ := B.boost (b + 2) (by omega) {t}
    have ne := (zeros t).not.mpr (disjoint_singleton_right.mp disjoint)
    have hm : b ≤ d + (b + 2) := by omega
    obtain ⟨u, hu, eu⟩ := lift _ hm k hk
    refine ⟨(k t)⁻¹ • u t, fun n hn h hh w hw ew => ?_⟩
    -- Cancel g off D. Interpolation gives k w = h u even on D.
    have cross : sm k w = sm h u := by
      have mem := P.mult hm hu hh
      rw [add_right_comm] at mem
      apply cancel P (hn.trans (Nat.le_add_right _ _)) z (P.mult hn hw hk) mem
      rw [sm_comm g k, ← ew, sm_comm g h, ← eu, sm_comm k h]
    apply (scancel ne).mp
    rw [smul_comm (k t) (h t), smul_inv_smul₀ ne]
    exact congrFun cross t
  choose f hf using value
  refine ⟨f, ?_, funext fun t => hf t m hd g hg v hv rfl⟩
  intro n hn h hh
  obtain ⟨w, hw, ew⟩ := lift n hn h hh
  have eq : w = sm h f := funext fun t => hf t n hn h hh w hw ew
  exact eq ▸ hw

lemma onto [Infinite T] (P : High B b U) (hd : S.card = d) (a : T → R) :
    ∃ f ∈ low B b U d, ∀ t ∈ S, f t = a t := by
  -- Boost by g with zero set D and interpolate once at S ∪ D.
  obtain ⟨D, hD, disj, g, hg, z⟩ := B.boost (b + 2) (by omega) S
  have hm : b ≤ d + (b + 2) := by omega
  have size : (S ∪ D).card = d + (b + 2) := by
    rw [card_union_of_disjoint disj.symm, hd, hD]
  obtain ⟨v, hv, e⟩ := (P.code hm).onto size (sm g a)
  have van (t) (ht : t ∈ D) : v t = 0 := by
    rw [e t (mem_union_right _ ht), sm_apply, (z t).mpr ht, zero_smul]
  obtain ⟨f, hf, rfl⟩ := divide_low P hm hD hg z hv van
  refine ⟨f, hf, fun t ht => ?_⟩
  exact (scancel ((z t).not.mpr (disjoint_right.mp disj ht))).mp (e t (mem_union_left _ ht))

lemma ext (P : High B b U) (hd : S.card = d)
    {f f'} (hf : f ∈ low B b U d) (hf' : f' ∈ low B b U d)
    (e : ∀ t ∈ S, f t = f' t) : f = f' := by
  funext t
  obtain ⟨D, hc, dd, g, hg, z⟩ := B.boost (b + 2) (by omega) ({t} ∪ S)
  rw [disjoint_union_right, disjoint_singleton_right] at dd
  have hs : (S ∪ D).card = d + (b + 2) := by
    rw [card_union_of_disjoint dd.2.symm, hd, hc]
  have h : b ≤ d + (b + 2) := by omega
  refine (scancel ((z t).not.mpr dd.1)).mp
    (congrFun ((P.code h).ext (hf _ h g hg) (hf' _ h g hg) hs ?_) t)
  intro r hr
  rw [sm_apply, sm_apply]
  rcases mem_union.mp hr with hr|hr
  · rw [e r hr]
  · rw [(z r).mpr hr, zero_smul, zero_smul]

end LowAux

lemma High.lowCode [Infinite T] (P : High B b U) (d : ℕ) :
    Code d (low B b U d) where
  onto hd := LowAux.onto P hd
  ext hf hf' _ hd := LowAux.ext P hd hf hf'
  zero n hn g _ := by
    have e : sm g (0 : T → R) = 0 := funext fun _ => smul_zero _
    rw [e]; exact (P.code hn).zero
  add {f f'} hf hf' n hn g hg := by
    have e : sm g (f + f') = sm g f + sm g f' := funext fun _ => smul_add ..
    rw [e]; exact (P.code hn).add (hf _ hn g hg) (hf' _ hn g hg)
  mul {f} hf r n hn g hg := by
    have e : sm g (rm f r) = rm (sm g f) r := funext fun _ => (smul_mul_assoc ..).symm
    rw [e]; exact (P.code hn).mul (hf _ hn g hg) _

lemma High.lower [Infinite T] (P : High B b U) : High B 1 (low B b U) where
  code _ := P.lowCode _
  mult {d n f g} _ hf hg m hm h hh := by
    have e : sm h (sm g f) = sm (g * h) f := by
      ext; rw [sm_apply, sm_apply, sm_apply, Pi.mul_apply, mul_smul, smul_comm]
    rw [e, add_assoc]
    exact hf _ (by omega) _ (B.mul_mem hg hh)

/-- Recover any interpolation coefficient from one d+≥2 coefficient,
up to scalar. The witnesses depend only on the scalar system. -/
lemma coeff_lift (B : Base T k) (R : Type*) [Ring R] [Algebra k R]
    {S : Finset T} {b d e} (hc : S.card = d) (hd : b ≤ d) (he : d + 2 ≤ e)
    {s} (hs : s ∈ S) (t : T) :
    ∃ F : Finset T, F.card = e ∧ s ∈ F ∧ ∃ a : k,
      ∀ (U : ℕ → Set (T → R)), High B b U →
        coeff (U d) S s t = a • coeff (U e) F s t := by
  obtain ⟨D, hD, dd, g, hg, z⟩ := B.boost (e - d) (by omega) ({t} ∪ S)
  rw [disjoint_union_right, disjoint_singleton_right] at dd
  have hd' : d + (e - d) = e := by omega
  have hc' : (S ∪ D).card = e := by
    rw [card_union_of_disjoint dd.2.symm, hc, hD, hd']
  refine ⟨_, hc', mem_union_left _ hs, (g t)⁻¹ * g s, fun U P => ?_⟩
  have c := P.code hd
  have m := P.mult hd (c.coeff_mem hc s) hg
  rw [hd'] at m
  have hz : ∀ r ∈ S ∪ D, r ≠ s → sm g (coeff (U d) S s) r = 0 := by
    intro r hr ne
    rw [sm_apply]
    rcases mem_union.mp hr with hr|hr
    · rw [(c.coeff_spec hc s).2 r hr, ite_eq_right ne, smul_zero]
    · rw [(z r).mpr hr, zero_smul]
  have h := (P.code (d := e) (by omega)).by_site m hc' s hz t
  rw [sm_apply, sm_apply, c.coeff_self hc hs, mul_smul_comm, mul_one] at h
  rw [mul_smul, ← h, inv_smul_smul₀ ((z t).not.mpr dd.1)]

end OAI.NumberTheory.BSD.RADCOM.C11.XY
