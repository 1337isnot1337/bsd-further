/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Tame
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.ValProper
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Const
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Group
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Bound
import OAI.NumberTheory.AdditiveExtension

/-!
# Canonical metrics

Compatibility with a rigidified isometry under doubling. Uniqueness,
isometry of rigidified isomorphisms, functoriality, size calculus.

The main interface is `Line.gauge`, `Line.size`, for lines satisfying
`Line.Canonical` (such as the elliptic theta line, as we'll show)
on group spaces with ValProper and ProperConnected.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {X Y : Space KB} [X.Group] [Y.Group]
variable {L M : Line X} {g h : Gauge X} {r : RP} {v : Abs r} {s t : X.Fn}

namespace Gauge

/--
Tame gauge with rigidified doubling isometry on twice the line.
Rigidification means scalar one at the origin over KB.
-/
structure IsCanonical (L : Line X) (g : Gauge X) : Prop where
  tame : Tame L g
  double
    : ∃ d ∈ (8 • L - (2 • L).pull (2 • 𝟙 X)).sects,
      IsUnit d ∧ d (0 : X (LR.self KB)) = 1
        ∧ ∀ ⦃r⦄ (v : Abs r) (x : X (LR.self KB)),
          v.abs (d x) * g.weight v x ^ 8 = g.weight v (2 • x) ^ 2

namespace IsCanonical

theorem zero : IsCanonical (0 : Line X) 0 where
  tame := .zero
  double := by
    refine ⟨1, ?_, isUnit_one, rfl, by simp⟩
    simpa only [smul_zero, Line.pull_zero, sub_zero] using (Line.one_mem (X := X))

theorem add (hg : IsCanonical L g) (hh : IsCanonical M h) : IsCanonical (L + M) (g + h) where
  tame := hg.tame.add hh.tame
  double := by
    obtain ⟨d, hd, ud, ed, wd⟩ := hg.double
    obtain ⟨e, he, ue, ee, we⟩ := hh.double
    refine ⟨d * e, ?_, ud.mul ue, by rw [Fn.mul_apply, ed, ee, one_mul], ?_⟩
    · rw [smul_add, smul_add, Line.pull_add, add_sub_add_comm]
      exact Line.mul_mem hd he
    · intro r v x
      rw [Fn.mul_apply, map_mul, weight_add, weight_add, mul_pow, mul_pow, mul_mul_mul_comm, wd, we]

omit [X.Group] in
private theorem recip (e : s * t = 1) (x : X (LR.self KB)) : (t x : KB) = (s x : KB)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (congrArg (fun z : X.Fn => z x) e)).symm

theorem neg (hg : IsCanonical L g) : IsCanonical (-L) (-g) where
  tame := hg.tame.neg
  double := by
    obtain ⟨d, hd, ud, ed, wd⟩ := hg.double
    obtain ⟨e, he⟩ := ud.exists_right_inv
    refine ⟨e, ?_, IsUnit.of_mul_eq_one _ ((mul_comm ..).trans he), ?_, ?_⟩
    · rw [smul_neg, smul_neg, Line.pull_neg, neg_sub_neg, ← neg_sub]
      exact Line.inv_mem_of_mul hd he
    · rw [recip he, ed]
      exact inv_one
    · intro r v x
      rw [recip he, map_inv₀, weight_neg, weight_neg, inv_pow, inv_pow, ← mul_inv, wd]

theorem sub (hg : IsCanonical L g) (hh : IsCanonical M h) : IsCanonical (L - M) (g - h) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hg.add hh.neg

theorem pull (hg : IsCanonical L g) {f : Y ⟶ X} (hf : f.Additive)
    : IsCanonical (L.pull f) (g.pull f) where
  tame := hg.tame.pull f
  double := by
    obtain ⟨d, hd, ud, ed, wd⟩ := hg.double
    refine ⟨f.comap d, ?_, ud.map f.comap, ?_, ?_⟩
    · have e : ((2 • L).pull f).pull (2 • 𝟙 Y) = ((2 • L).pull (2 • 𝟙 X)).pull f := by
        have he : (2 • 𝟙 Y) ≫ f = f ≫ (2 • 𝟙 X) := Hom.ext _ _ fun _ => hf.map_nsmul _ _
        exact congrArg (2 • L).pull he
      rw [← Line.pull_nsmul, ← Line.pull_nsmul, e, ← Line.pull_sub]
      exact Line.comap_mem _ f hd
    · rw [Hom.comap_apply, hf.map_zero, ed]
    · intro r v y
      rw [Hom.comap_apply, weight_pull, weight_pull, hf.map_nsmul, wd]

theorem origin (hg : IsCanonical L g) (v : Abs r) : g.weight v 0 = 1 := by
  obtain ⟨d, -, -, ed, wd⟩ := hg.double
  have h := wd v 0
  rw [ed, map_one, one_mul, smul_zero] at h
  apply (pow_eq_one_iff_of_nonneg (g.pos v _).le (n := 6) (by decide)).mp
  apply mul_left_cancel₀ (pow_pos (g.pos v 0) 2).ne'
  rw [← pow_add, mul_one]
  exact h

open Line in
/-- Use a rigidified unit as a frame and give it norm one. -/
private theorem exists_rigid (hs : s ∈ L.sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1) :
    ∃ k, IsCanonical L k ∧ ∀ {r} (v : Abs r) x, v.abs (s x) * k.weight v x = 1 := by
  obtain ⟨t, ht⟩ := u.exists_right_inv
  have ut : IsUnit t := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans ht)
  have et : t (0 : X (LR.self KB)) = 1 := by
    rw [Gauge.IsCanonical.recip ht, e]
    exact inv_one
  let k : Gauge X := fun _ v x => Real.log (v.abs (t x))
  have hk {r} (v : Abs r) x : k.weight v x = v.abs (t x) :=
    Real.exp_log (v.abs.pos ((ut.map (Fn.eval x)).ne_zero))
  have h1 {r} (v : Abs r) x : v.abs (s x) * k.weight v x = 1 := by
    rw [hk, ← map_mul, ← Fn.mul_apply, ht, Fn.one_apply, map_one]
  have u₂ := u.pow 2
  refine ⟨k, ⟨?_, ?_⟩, h1⟩
  · apply Gauge.Tame.pencil
    refine
      ⟨Line.pow_mem hs 2, Line.pow_mem hs 2, fun _ x => .inl (u₂.map (Fn.eval x)), 1, by decide, ?_⟩
    intro r v x
    rw [max_self, Fn.pow_apply, map_pow, ← mul_pow, h1]
    simp

  · refine
      ⟨s ^ 8 * (2 • 𝟙 X).comap (t ^ 2), ?_, (u.pow _).mul ((ut.pow _).map _), by simp [e, et], ?_⟩
    · rw [sub_eq_add_neg, ← pull_neg, ← smul_neg]
      exact Line.mul_mem (pow_mem hs _) (comap_mem _ _ (pow_mem (inv_mem_of_mul hs ht) _))
    · intro r v x
      rw [Fn.mul_apply, Fn.pow_apply, Hom.comap_apply, Hom.nsmul_apply, Space.id_apply,
        Fn.pow_apply, map_mul, map_pow, map_pow, mul_right_comm, ← mul_pow, h1, one_pow, one_mul,
        hk]

variable [X.ProperConnected] [X.ValProper]

/-- On the zero line the logarithmic weight quadruples under doubling.
Its finite supremum is therefore at most a quarter of itself. -/
private theorem nonpos (hg : IsCanonical (0 : Line X) g) (v : Abs r) (x : X (LR.self KB)) :
    g r v x ≤ 0 := by
  obtain ⟨N, hN, bound⟩ := hg.tame.bound Line.one_mem
  have hb : BddAbove (Set.range (g r v)) := by
    refine ⟨Real.log (kCost r N), ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [Real.le_log_iff_exp_le (kCost_pos r hN)]
    simpa only [Fn.one_apply, map_one, one_mul, weight] using bound v y
  obtain ⟨d, hd, -, ed, wd⟩ := hg.double
  rw [smul_zero, smul_zero, Line.pull_zero, sub_zero, Line.mem_zero] at hd
  let B := ⨆ y, g r v y
  have hB : B ≤ B / 4 := by
    apply ciSup_le
    intro y
    have eq := wd v y
    rw [reg_const hd y 0, ed, map_one, one_mul, weight, weight, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, Real.exp_eq_exp] at eq
    norm_num at eq
    have upper : g r v (2 • y) ≤ B := le_ciSup hb _
    linarith only [eq, upper]
  exact (le_ciSup hb x).trans (show B ≤ 0 by linarith only [hB])

theorem unique (hg : IsCanonical L g) (hh : IsCanonical L h) : g = h := by
  have le {a b : Gauge X} (ha : IsCanonical L a) (hb : IsCanonical L b)
      (r : RP) (v : Abs r) (x : X (LR.self KB)) : a r v x ≤ b r v x := by
    have diff := ha.sub hb
    rw [sub_self] at diff
    exact sub_nonpos.mp (diff.nonpos v x)
  exact funext fun r => funext fun v => funext fun x => (le hg hh r v x).antisymm (le hh hg r v x)

/-- Any rigidified unit section has norm identically one. -/
theorem unit
    (hg : IsCanonical L g) (hs : s ∈ L.sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1)
    (v : Abs r) (x : X (LR.self KB))
    : v.abs (s x) * g.weight v x = 1 := by
  obtain ⟨k, hk, h⟩ := exists_rigid hs u e
  rw [hg.unique hk]
  exact h v x

end IsCanonical
end Gauge

namespace Line

/--
Admission of a canonical gauge. This is stable under sums and
negatives, and pullback by group homomorphisms.
-/
@[expose]
def Canonical (L : Line X) : Prop := ∃ g, Gauge.IsCanonical L g

theorem Canonical.zero : Canonical (0 : Line X) := ⟨_, .zero⟩

theorem Canonical.add (hL : L.Canonical) (hM : M.Canonical) : (L + M).Canonical :=
  hL.elim fun _ hg => hM.elim fun _ hh => ⟨_, hg.add hh⟩

theorem Canonical.neg (hL : L.Canonical) : (-L).Canonical := hL.elim fun _ hg => ⟨_, hg.neg⟩

theorem Canonical.pull (hL : L.Canonical) {f : Y ⟶ X} (hf : f.Additive) : (L.pull f).Canonical :=
  hL.elim fun _ hg => ⟨_, hg.pull hf⟩

private def good : AddSubgroup (Line X) where
  carrier := {L | L.Canonical}
  zero_mem' := Canonical.zero
  add_mem' := Canonical.add
  neg_mem' := Canonical.neg

theorem Canonical.sub (hL : L.Canonical) (hM : M.Canonical) : (L - M).Canonical :=
  good.sub_mem hL hM

theorem Canonical.nsmul (hL : L.Canonical) (n : ℕ) : (n • L).Canonical := good.nsmul_mem hL n

theorem Canonical.zsmul (hL : L.Canonical) (n : ℤ) : (n • L).Canonical := good.zsmul_mem hL n

theorem Canonical.sum {ι : Type*} {S : Finset ι} {L : ι → Line X} (h : ∀ i ∈ S, (L i).Canonical)
    : (∑ i ∈ S, L i).Canonical :=
  good.sum_mem h

theorem Canonical.of_rigid (hs : s ∈ L.sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1)
    : L.Canonical := by
  obtain ⟨k, hk, -⟩ := Gauge.IsCanonical.exists_rigid hs u e
  exact ⟨k, hk⟩

omit [X.Group] in
private theorem normalize (hs : s ∈ L.sects) (u : IsUnit s) (o : X (LR.self KB))
    : ∃ t ∈ L.sects, IsUnit t ∧ t o = 1 ∧ (s o : KB) • t = s := by
  have hn : (s o : KB) ≠ 0 := (u.map (Fn.eval o)).ne_zero
  refine ⟨(s o : KB)⁻¹ • s, L.sects.smul_of_tower_mem _ hs, ?_, ?_, smul_inv_smul₀ hn _⟩
  · rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hn)).map _).mul u
  · exact inv_mul_cancel₀ hn

theorem Canonical.of_unit (hs : s ∈ L.sects) (u : IsUnit s) : L.Canonical :=
  let ⟨_, ht, ut, et, _⟩ := normalize hs u 0
  of_rigid ht ut et

/-! Extend additively so the formal size arithmetic doesn't have to
mention side conditions at every step. No estimates on this arbitrary
extension are used. -/

private def logWeight (v : Abs r) (x : X (LR.self KB)) (L : Line X) (a : ℝ) : Prop :=
  ∃ g, Gauge.IsCanonical L g ∧ g r v x = a

private theorem logWeight_add (v : Abs r) (x : X (LR.self KB)) :
    ∀ L M a b, logWeight v x L a → logWeight v x M b → logWeight v x (L + M) (a + b) := by
  rintro L M _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
  exact ⟨g + h, hg.add hh, rfl⟩

private theorem hasHom (v : Abs r) (x : X (LR.self KB))
    : ∃ b : Line X →+ ℝ,
      (x = 0 → ∀ L, b L = 0)
        ∧ (X.ProperConnected → X.ValProper → ∀ ⦃L g⦄, Gauge.IsCanonical L g → b L = g r v x) := by
  by_cases hx : x = 0
  · subst x
    exact ⟨
      0,
      fun _ _ => rfl,
      fun _ _ _ _ hg => Real.exp_injective (Real.exp_zero.trans (hg.origin v).symm)
    ⟩
  by_cases hX : X.ProperConnected ∧ X.ValProper
  swap
  · exact ⟨0, fun _ _ => rfl, fun h h' => (hX ⟨h, h'⟩).elim⟩
  obtain ⟨_, _⟩ := hX
  obtain ⟨b, hb⟩ := (AdditiveExtension.extend_add_iff (Module.Baer.of_divisible ℝ)
      (logWeight v x) (logWeight_add v x)).mpr (by
    rintro L _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    rw [hg.unique hh])
  exact ⟨b, fun h => (hx h).elim, fun _ _ _ g hg => hb _ _ ⟨g, hg, rfl⟩⟩

private def hom (v : Abs r) (x : X (LR.self KB)) := (hasHom v x).choose

variable (L M v) (x : X (LR.self KB))

/--
Positive frame weight in the canonical metric, with arbitrary
additive-in-logs extension outside the domain of canonicity. Use
`gauge_eq` to compute.
-/
def gauge : ℝ := Real.exp (hom v x L)

theorem gauge_pos : 0 < L.gauge v x := Real.exp_pos _

theorem gauge_nonneg : 0 ≤ L.gauge v x := (L.gauge_pos v x).le

@[simp]
theorem gauge_origin : L.gauge v 0 = 1 := by
  unfold gauge hom
  rw [(hasHom v (0 : X (LR.self KB))).choose_spec.1 rfl, Real.exp_zero]

@[simp]
theorem gauge_zero : (0 : Line X).gauge v x = 1 := by simp [gauge]

theorem gauge_add : (L + M).gauge v x = L.gauge v x * M.gauge v x := by
  simp only [gauge, map_add, Real.exp_add]

theorem gauge_neg : (-L).gauge v x = (L.gauge v x)⁻¹ := by
  simp only [gauge, map_neg, Real.exp_neg]

theorem gauge_sub : (L - M).gauge v x = L.gauge v x / M.gauge v x := by
  simp only [gauge, map_sub, Real.exp_sub]

theorem gauge_nsmul (n : ℕ) : (n • L).gauge v x = L.gauge v x ^ n := by
  simp only [gauge, map_nsmul, nsmul_eq_mul, Real.exp_nat_mul]

theorem gauge_sum {ι : Type*} (S : Finset ι) (L : ι → Line X)
    : (∑ i ∈ S, L i).gauge v x = ∏ i ∈ S, (L i).gauge v x := by
  simp only [gauge, map_sum, Real.exp_sum]

/-- Fiber norm in the gauge. -/
@[expose]
def size (L : Line X) (v : Abs r) (s : X.Fn) (x : X (LR.self KB)) : ℝ := v.abs (s x) * L.gauge v x

@[simp]
theorem size_zero : L.size v 0 x = 0 := by simp [size]
@[simp]
theorem size_one : L.size v 1 x = L.gauge v x := by simp [size]

variable (s t)

theorem size_nonneg : 0 ≤ L.size v s x := mul_nonneg (v.abs.nonneg _) (L.gauge_nonneg ..)

theorem size_pos_iff : 0 < L.size v s x ↔ s x ≠ 0 := by
  rw [size, mul_pos_iff_of_pos_right (L.gauge_pos ..), (v.abs.nonneg _).lt_iff_ne', ne_eq,
    v.abs.eq_zero]

@[simp]
theorem size_origin : L.size v s 0 = v.abs (s (0 : X (LR.self KB))) := by simp [size]

@[simp]
theorem size_zero_line : (0 : Line X).size v s x = v.abs (s x) := by simp [size]

@[simp]
theorem size_neg : L.size v (-s) x = L.size v s x := by simp [size]

theorem size_smul (c : KB) : L.size v (c • s) x = v.abs c * L.size v s x := by
  rw [size, Fn.smul_apply]
  change v.abs (c * (s x : KB)) * _ = _
  rw [map_mul, mul_assoc]
  rfl

theorem size_mul : (L + M).size v (s * t) x = L.size v s x * M.size v t x := by
  simp only [size, Fn.mul_apply, map_mul, gauge_add]
  exact mul_mul_mul_comm ..

theorem size_pow (n : ℕ) : (n • L).size v (s ^ n) x = L.size v s x ^ n := by
  simp only [size, Fn.pow_apply, map_pow, gauge_nsmul, mul_pow]

theorem size_prod {ι : Type*} (S : Finset ι) (L : ι → Line X) (s : ι → X.Fn)
    : (∑ i ∈ S, L i).size v (∏ i ∈ S, s i) x = ∏ i ∈ S, (L i).size v (s i) x := by
  simp only [size, Fn.prod_apply, map_prod, gauge_sum, Finset.prod_mul_distrib]

theorem size_add_le : L.size v (s + t) x ≤ archLoss r 2 * max (L.size v s x) (L.size v t x) := by
  simp only [size, Fn.add_apply]
  rw [← max_mul_of_nonneg _ _ (L.gauge_nonneg ..), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (v.add_le ..) (L.gauge_nonneg ..)

variable {L M s t v x}

theorem size_sum_le
    {ι : Type*} (S : Finset ι)
    {s : ι → X.Fn} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ S, L.size v (s i) x ≤ B)
    : L.size v (∑ i ∈ S, s i) x ≤ archLoss r S.card * B := by
  have gp := L.gauge_pos v x
  rw [size, Fn.sum_apply, ← le_div_iff₀ gp, mul_div_assoc]
  exact v.sum_le _ (div_nonneg hB gp.le) (fun i hi => (le_div_iff₀ gp).mpr (h i hi))

variable [X.ProperConnected] [X.ValProper]

/-- Away from the normalized origin the canonical data force the gauge
exactly on lines with a positive canonical multiple. -/
theorem gauge_forced_iff (L : Line X) (v : Abs r) (hx : x ≠ 0) :
    (∀ b : Line X →+ ℝ, (x = 0 → ∀ M, b M = 0) →
      (∀ ⦃M g⦄, Gauge.IsCanonical M g → b M = g r v x) → Real.exp (b L) = L.gauge v x) ↔
    ∃ n : ℕ, 0 < n ∧ (n • L).Canonical := by
  have prescribed : ∀ M a, logWeight v x M a → hom v x M = a := by
    rintro M _ ⟨g, hg, rfl⟩
    exact (hasHom v x).choose_spec.2 inferInstance inferInstance hg
  have criterion := AdditiveExtension.forced_value_iff (logWeight v x)
    ⟨0, .zero, rfl⟩ (logWeight_add v x) ⟨hom v x, prescribed⟩ L
  constructor
  · intro forced
    have eq (b : Line X →+ ℝ) (hb : ∀ M a, logWeight v x M a → b M = a) :
        Real.exp (b L) = L.gauge v x :=
      forced b (fun h => (hx h).elim) (fun _ g hg => hb _ _ ⟨g, hg, rfl⟩)
    obtain ⟨n, P, Q, _, _, hn, ⟨g, hg, _⟩, ⟨h, hh, _⟩, e⟩ :=
      criterion.mp fun b c hb hc => Real.exp_injective ((eq b hb).trans (eq c hc).symm)
    refine ⟨n, hn, ?_⟩
    have diff : (Q - P).Canonical := ⟨h - g, hh.sub hg⟩
    rwa [← e, add_sub_cancel_left] at diff
  · rintro ⟨n, hn, g, hg⟩ b _ hb
    have sat := criterion.mpr ⟨n, 0, n • L, 0, g r v x, hn, ⟨0, .zero, rfl⟩,
      ⟨g, hg, rfl⟩, zero_add _⟩
    apply congrArg Real.exp
    refine sat b (hom v x) ?_ prescribed
    rintro M _ ⟨h, hh, rfl⟩
    exact hb hh

theorem gauge_eq (h : Gauge.IsCanonical L g) (v : Abs r) (x : X (LR.self KB))
    : L.gauge v x = g.weight v x :=
  congrArg Real.exp ((hasHom v x).choose_spec.2 inferInstance inferInstance h)

theorem size_rigid
    (hs : s ∈ L.sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1) (v : Abs r)
    (x : X (LR.self KB))
    : L.size v s x = 1 := by
  obtain ⟨_, hg, h⟩ := Gauge.IsCanonical.exists_rigid hs u e
  rw [size, gauge_eq hg]
  exact h v x

theorem size_unit (hs : s ∈ L.sects) (u : IsUnit s) (v : Abs r) (x : X (LR.self KB))
    : L.size v s x = v.abs (s (0 : X (LR.self KB))) := by
  obtain ⟨t, ht, ut, et, eq⟩ := normalize hs u 0
  nth_rw 1 [← eq]
  rw [size_smul, size_rigid ht ut et, mul_one]

/-- Every rigidified isomorphism is pointwise isometric. -/
theorem gauge_rigid
    (hs : s ∈ (M - L).sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1) (v : Abs r)
    (x : X (LR.self KB))
    : v.abs (s x) * M.gauge v x = L.gauge v x := by
  have h := size_rigid hs u e v x
  rwa [size, gauge_sub, ← mul_div_assoc, div_eq_one_iff_eq (L.gauge_pos ..).ne'] at h

theorem size_rigid_mul
    (hs : s ∈ (M - L).sects) (u : IsUnit s) (e : s (0 : X (LR.self KB)) = 1) (v : Abs r) (t : X.Fn)
    (x : X (LR.self KB))
    : M.size v (s * t) x = L.size v t x := by
  rw [← sub_add_cancel M L, size_mul, size_rigid hs u e, one_mul]

theorem Canonical.bound (hL : L.Canonical) (hs : s ∈ L.sects)
    : ∃ N, 0 < N ∧ ∀ ⦃r⦄ (v : Abs r) x, L.size v s x ≤ kCost r N := by
  obtain ⟨_, hg⟩ := hL
  simpa only [size, gauge_eq hg] using hg.tame.bound hs

variable [Y.ProperConnected] [Y.ValProper] {f : Y ⟶ X}

theorem Canonical.gauge_pull (hL : L.Canonical) (hf : f.Additive) (v : Abs r) (y : Y (LR.self KB))
    : (L.pull f).gauge v y = L.gauge v (f y) := by
  obtain ⟨_, hg⟩ := hL
  rw [gauge_eq (hg.pull hf), gauge_eq hg, Gauge.weight_pull]

theorem Canonical.size_pull
    (hL : L.Canonical) (hf : f.Additive) (v : Abs r) (s : X.Fn) (y : Y (LR.self KB))
    : (L.pull f).size v (f.comap s) y = L.size v s (f y) := by
  rw [size, hL.gauge_pull hf]
  rfl

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
