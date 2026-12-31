/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.High

/-!
# Normalized paths
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

variable {T k R : Type*} [Zero T] [Field k] [Ring R] [Algebra k R]
variable {B : Base T k} {U : ℕ → Set (T → R)}
local notation "ι" => algebraMap k R

/-- A system normalized so that the degree-one code consists of constants. -/
structure Normal (B : Base T k) (U : ℕ → Set (T → R)) : Prop extends High B 1 U where
  one : 1 ∈ U 1

/-- Normalization gauge. -/
def High.tau (P : High B 1 U) (t : T) : Rˣ :=
  let c := P.code (Nat.le_refl 1)
  ⟨coeff (U 1) {0} 0 t, coeff (U 1) {t} t 0, c.back_one .., c.back_one ..⟩

lemma High.tau_zero (P : High B 1 U) : P.tau 0 = 1 :=
  Units.ext ((P.code (Nat.le_refl 1)).coeff_self
    (card_singleton 0) (mem_singleton_self _))

lemma High.normal (P : High B 1 U) :
    Normal B (fun d => strip P.tau (U d)) where
  toHigh := P.stripped P.tau
  one := by
    rw [mem_strip, act_eq, mul_one]
    exact (P.code (Nat.le_refl 1)).coeff_mem (card_singleton 0) 0

namespace Normal

lemma c1 (N : Normal B U) : Code 1 (U 1) := N.code le_rfl

lemma c2 (N : Normal B U) : Code 2 (U 2) := N.code (by decide)

lemma const (N : Normal B U) (r : R) : (fun _ => r) ∈ U 1 := by
  have e : rm (1 : T → R) r = (fun _ => r) := funext fun _ => one_mul _
  exact e ▸ N.c1.mul N.one r

lemma deg_one (N : Normal B U) {f} (hf : f ∈ U 1) :
    f = fun _ => f 0 :=
  N.c1.ext_one hf (N.const _) 0 rfl

lemma scalar (N : Normal B U) {d g} (hg : g ∈ B.H d) (r : R) :
    (fun t => g t • r) ∈ U (d + 1) := by
  rw [Nat.add_comm d]; exact N.mult le_rfl (N.const r) hg

lemma scalar' (N : Normal B U) {d g} (hg : g ∈ B.H d) :
    (fun t => ι (g t)) ∈ U (d + 1) := by
  simpa only [Algebra.smul_def, mul_one] using N.scalar hg (1 : R)

lemma up (N : Normal B U) {d} (hd : 1 ≤ d) {f} (hf : f ∈ U d) :
    sm B.s f ∈ U (d+1) :=
  N.mult hd hf B.s_mem

variable [Infinite T]

lemma down (N : Normal B U) {d} (hd : 1 ≤ d) {f}
    (hf : f ∈ U (d+1)) (h : f 0 = 0) : ∃ g ∈ U d, f = sm B.s g := by
  refine N.toHigh.divide hd (card_singleton 0) B.s_mem ?_ hf ?_
  · intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [B.s0]
    · simp [B.s1 t ht, ht]
  · simpa using h

lemma down₂ (N : Normal B U) {f} (hf : f ∈ U 2) (h : f 0 = 0) :
    ∃ r : R, f = fun t => B.s t • r := by
  obtain ⟨g, hg, rfl⟩ := N.down le_rfl hf h
  exact ⟨g 0, congrArg (sm B.s) (N.deg_one hg)⟩

lemma span₂ (N : Normal B U) {ν} (hm : ν ∈ U 2) (ho : ν 0 = 1)
    {f} (hf : f ∈ U 2) :
    ∃ r : R, f = rm ν (f 0) + (fun t => B.s t • r) := by
  obtain ⟨r, hr⟩ := N.down₂ (N.c2.sub hf (N.c2.mul hm (f 0))) (by simp [ho])
  exact ⟨r, by rw [← hr, add_sub_cancel]⟩

/-- In degree d + 2 with d positive, match the value at the origin by
multiplying a degree-d word by x. The difference is divisible by s. -/
lemma span (N : Normal B U) {d} (hd : 1 ≤ d) {f} (hf : f ∈ U (d + 2)) :
    ∃ g ∈ U d, ∃ h ∈ U (d + 1), f = sm B.x g + sm B.s h := by
  obtain ⟨g, hg, e⟩ := (N.code hd).eval hd 0 (f 0)
  have diff := (N.code (by omega)).sub hf (N.mult hd hg B.x_mem)
  obtain ⟨h, hh, he⟩ := N.down (d := d + 1) (by omega) diff (by simp [B.x0, e])
  exact ⟨g, hg, h, hh, sub_eq_iff_eq_add'.mp he⟩

lemma map_of_generator (N : Normal B U)
    {R' : Type*} [Ring R'] [Algebra k R'] {U'} (N' : Normal B U')
    (φ : R →ₐ[k] R') {ν} (hm : ν ∈ U 2) (ho : ν 0 = 1)
    (hm' : (fun t => φ (ν t)) ∈ U' 2) {d} (hd : 1 ≤ d) {f} (hf : f ∈ U d) :
    (fun t => φ (f t)) ∈ U' d := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  clear hd
  induction n using Nat.twoStepInduction generalizing f with
  | zero =>
    rw [N.deg_one hf]
    exact N'.const _
  | one =>
    obtain ⟨r, e⟩ := N.span₂ hm ho hf
    rw [e]
    simp only [Pi.add_apply, rm_apply, map_add, map_mul, map_smul]
    exact N'.c2.add (N'.c2.mul hm' _) (N'.scalar B.s_mem _)
  | more n ih₀ ih₁ =>
    obtain ⟨g, hg, h, hh, rfl⟩ := N.span (d := n + 1) (by omega) hf
    simp only [Pi.add_apply, sm_apply, map_add, map_smul]
    exact (N'.code (by omega)).add (N'.mult (by omega) (ih₀ hg) B.x_mem)
      (N'.up (by omega) (ih₁ hh))

/-- Choose the degree-two generator normalized to take value 1 at the
origin, adjusted so the expansion of `xν` does not require an `x` term. -/
lemma generator (N : Normal B U) :
    ∃ ν ∈ U 2, ν 0 = 1 ∧ ∃ X Y : R,
      ∀ t, t ≠ 0 → ι (B.x t) * ν t = ν t * X + ι (B.y t) + Y := by
  -- Expand y = x f + s g and g = x a + s v, then collect the x terms.
  obtain ⟨f, hf, g, hg, ey⟩ := N.span (d := 2) (by decide) (N.scalar' B.y_mem)
  obtain ⟨a, ha, v, hv, eg⟩ := N.span le_rfl hg
  let ν := f + sm B.s a
  have hm : ν ∈ U 2 := N.c2.add hf (N.up le_rfl ha)
  have ho : ν 0 = 1 := by
    simpa [ν, B.s0, B.x0, B.y0] using (congrFun ey 0).symm
  obtain ⟨Y, ev⟩ := N.span₂ hm ho (N.c2.neg hv)
  refine ⟨ν, hm, ho, (-v) 0, Y, fun t ht => ?_⟩
  have h : ι (B.y t) = ι (B.x t) * ν t + v t := by
    rw [← Algebra.smul_def]
    simpa [eg, ν, B.s1 t ht, smul_add, add_assoc] using congrFun ey t
  calc
    _ = ι (B.y t) + (-v) t := by rw [h, Pi.neg_apply, add_neg_cancel_right]
    _ = _ := by
      rw [congrFun ev t, Pi.add_apply, rm_apply, B.s1 t ht, one_smul, add_left_comm, add_assoc]

omit [Infinite T] in
/-- For a word of positive degree, multiplication by `s` sets its value at the
origin to zero. This same tuple belongs to every strictly higher degree. -/
lemma up_to (N : Normal B U) {d e} (hd : 1 ≤ d) (he : d < e) {f} (hf : f ∈ U d) :
    sm B.s f ∈ U e := by
  change d + 1 ≤ e at he
  induction e, he using Nat.le_induction with
  | base => exact N.up hd hf
  | succ e he ih =>
    have idem : sm B.s (sm B.s f) = sm B.s f := by
      funext t
      rcases eq_or_ne t 0 with rfl | ht
      · simp [B.s0]
      · simp [B.s1 t ht]
    rw [← idem]
    exact N.up (by omega) ih

/-- If multiplication by `x` acts on f by a right multiplier,
modulo the degree-two code, then f is zero. Indeed a nonzero leading
term in degree d maps to one in degree d+2. -/
lemma x_detect (N : Normal B U) {d} (hd : 1 ≤ d) {f} (hf : f ∈ U d)
    (X : R) {w} (hw : w ∈ U 2)
    (h : ∀ t, t ≠ 0 → ι (B.x t) * f t = f t * X + w t) : f = 0 := by
  have step {d} (hd : 1 ≤ d) {f} (hf : f ∈ U d)
      (h : ∀ t, t ≠ 0 → ι (B.x t) * f t = f t * X + w t) : f 0 = 0 := by
    -- In degree d + 2 the right side has zero leading term.
    have c : Code (d + 2) (U (d + 2)) := N.code (by omega)
    have e : sm B.x f = sm B.s (rm f X) + sm B.s w := by
      refine c.ext_away (N.mult hd hf B.x_mem) (c.add
        (N.up_to hd (by omega) ((N.code hd).mul hf X))
        (N.up_to (by decide) (by omega) hw)) 0 ?_
      intro t ht
      simp only [sm_apply, B.s1 t ht, one_smul, Pi.add_apply, rm_apply]
      rw [Algebra.smul_def, h t ht]
    simpa [B.x0, B.s0] using congrFun e 0
  induction d, hd using Nat.le_induction generalizing f with
  | base => exact N.c1.ext_one hf N.c1.zero 0 (step le_rfl hf h)
  | succ d hd ih =>
    obtain ⟨g, hg, rfl⟩ := N.down hd hf (step (by omega) hf h)
    have hz := ih hg (fun t ht => by simpa [B.s1 t ht] using h t ht)
    funext t
    simp [hz]

omit [Algebra k R] in
private lemma y_identity (x y X Y v : R) (hxy : x * y = y * x)
    (hc : y^2 = x^3 - x)
    (h : x * v = v * X + y + Y) :
    let z := y * v - (v * Y + (x^2 + x * X + (X^2 - 1)))
    x * z = z * X + (v * (Y * X - X * Y) + (X^3 - X - Y^2)) := by
  dsimp
  rw [mul_sub, ← mul_assoc, hxy, mul_assoc, mul_add x, ← mul_assoc x, h]
  rw [mul_add, mul_add y, ← sq y, hc]
  clear h hxy hc
  grind

omit [Infinite T] in
private lemma residual (N : Normal B U) {ν} (hm : ν ∈ U 2) (X Y : R) :
    ∃ f ∈ U 5, ∀ t, t ≠ 0 →
      f t = ι (B.y t) * ν t - (ν t * Y + (ι (B.x t)^2 + ι (B.x t) * X + (X^2 - 1))) := by
  have c : Code 5 (U 5) := N.code (by decide)
  -- In degree five, yν and x² need no shift. Apply s to each lower term.
  have mν := N.up_to (e := 5) (by decide) (by decide) (N.c2.mul hm Y)
  have mx := N.up_to (e := 5) (by decide) (by decide) (N.scalar B.x_mem X)
  have mc := N.up_to (e := 5) le_rfl (by decide) (N.const (X^2 - 1))
  have mx₂ := N.scalar' (B.mul_mem B.x_mem B.x_mem)
  refine ⟨_, c.sub (N.mult (by decide) hm B.y_mem)
    (c.add mν (c.add (c.add mx₂ mx) mc)), ?_⟩
  intro t ht
  simp only [Pi.sub_apply, Pi.add_apply, sm_apply, B.s1 t ht, one_smul, rm_apply]
  simp only [Algebra.smul_def, Pi.mul_apply, map_mul, sq]

lemma derive_y (N : Normal B U) {ν} (hm : ν ∈ U 2) (ho : ν 0 = 1)
    {X Y : R} (hx : ∀ t, t ≠ 0 → ι (B.x t) * ν t = ν t * X + ι (B.y t) + Y) :
    Commute X Y ∧ Y^2 = X^3 - X ∧
    ∀ t, t ≠ 0 → ι (B.y t) * ν t =
      ν t * Y + (ι (B.x t)^2 + ι (B.x t) * X + (X^2 - 1)) := by
  obtain ⟨f, hf, ef⟩ := residual N hm X Y
  let w := rm ν (Y * X - X * Y) + fun t => B.s t • (X^3 - X - Y^2)
  have hw : w ∈ U 2 := N.c2.add (N.c2.mul hm _) (N.scalar B.s_mem _)
  have xf (t) (ht : t ≠ 0) : ι (B.x t) * f t = f t * X + w t := by
    have hc := congrArg ι (B.cubic t ht)
    rw [map_pow, map_sub, map_pow] at hc
    rw [ef t ht]
    simp only [w, Pi.add_apply, rm_apply, B.s1 t ht, one_smul]
    exact y_identity _ _ _ _ _ (Algebra.commutes ..) hc (hx t ht)
  obtain rfl := N.x_detect (by decide) hf X hw xf
  have hz : w = 0 := by
    refine N.c2.ext_away hw N.c2.zero 0 (fun t ht => ?_)
    simpa using (xf t ht).symm
  have h : Y * X - X * Y = 0 := by simpa [w, ho, B.s0] using congrFun hz 0
  refine ⟨(sub_eq_zero.mp h).symm, ?_, fun t ht => sub_eq_zero.mp (ef t ht).symm⟩
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa [w, B.s1 t ht, h] using congrFun hz t

end Normal

end OAI.NumberTheory.BSD.RADCOM.C11.XY
