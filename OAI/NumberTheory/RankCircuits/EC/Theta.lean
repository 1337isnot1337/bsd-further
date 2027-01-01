/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.EC.Phase
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Fay
import OAI.NumberTheory.QuadraticDefect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open UpperHalfPlane

/-- Elliptic theta data: lattice and choice of gauge only. -/
structure Theta where
  tau : ℍ
  s : ℂ
  sne : s ≠ 0
  gauge : Bichar Pt ℂ

namespace Theta

variable (T : Theta)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Complex coordinate with normalized periods 1, τ. -/
def coord : Z →ₗ[ℝ] ℂ where
  toFun z := Z.v z * (T.tau : ℂ) + Z.u z
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

lemma coord_def (z) : T.coord z = Z.v z * (T.tau : ℂ) + Z.u z := rfl

instance : FiniteDimensional ℝ Z := inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))

lemma coord_bijective : Function.Bijective T.coord := by
  constructor
  · intro x y h
    obtain ⟨e,f⟩ := indep_real T.tau h
    exact Z.ext f e
  · intro z
    let b := z.im / T.tau.im
    refine ⟨Z.mk (z.re - b * T.tau.re) b, ?_⟩
    apply Complex.ext <;> simp [coord_def, b, T.tau.im_ne_zero]

/-- Actual complex coordinate. -/
def chart : Z ≃L[ℝ] ℂ :=
  ((LinearEquiv.ofBijective T.coord T.coord_bijective).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ T.s T.sne).restrictScalars ℝ)).toContinuousLinearEquiv

lemma chart_def (x) : T.chart x = T.s * T.coord x := rfl

@[simp] lemma coord_chart_symm (t) : T.coord (T.chart.symm t) = t / T.s := by
  rw [eq_div_iff T.sne, mul_comm, ← chart_def, T.chart.apply_symm_apply]

lemma coord_lat (x) : T.coord x ∈ lat T.tau ↔ pr x = 0 := by
  rw [mem_lat, pr_eq_zero_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨b,a,T.coord_bijective.injective (by rw [← h]; simp [coord_def])⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,by simp [coord_def]⟩

def q : Bichar Z ℂ where
  toFun x y :=
    Complex.exp (((Z.v x : ℂ) * T.coord y - Z.area (bar x) y) * (Real.pi * Complex.I))
      * T.gauge (pr x) (pr y)
  nz := by simp
  left x y z := by
    rw [map_add pr, T.gauge.add_left, mul_mul_mul_comm (Complex.exp _) (T.gauge (pr x) _) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]
    ring
  right x y z := by
    rw [map_add pr, T.gauge.add_right, mul_mul_mul_comm (Complex.exp _) (T.gauge _ (pr y)) _ _,
      ← Complex.exp_add]
    congr 2
    simp [Z.area]
    ring

/-- The holomorphic periodic correction. -/
def lin : Bichar Z ℂ where
  toFun x y := Complex.exp (2 * Real.pi * Complex.I * Z.v x * T.coord y)
  nz := by simp
  left := by intros; rw [← Complex.exp_add]; congr 1; simp; ring
  right := by intros; rw [← Complex.exp_add]; congr 1; simp; ring

def frame : Bichar Z ℂ where
  toFun x y := T.q x y * T.q y x / T.lin x y
  nz := by simp
  left := by intros; simp only [expand_bichar]; ring_nf
  right := by intros; simp only [expand_bichar]; ring_nf

lemma frame_def (x y) : T.frame x y = T.q x y * T.q y x / T.lin x y := rfl

lemma frame_period {x} (hx : pr x = 0) (y) : T.frame x y = phase x y := by
  rw [frame_def, div_eq_iff (T.lin.ne_zero x y), phase_def, bar_period hx]
  change (Complex.exp _ * T.gauge (pr x) (pr y)) * (Complex.exp _ * T.gauge (pr y) (pr x))
    = Complex.exp _ * Complex.exp _
  rw [hx, Bichar.zero_left, Bichar.zero_right, mul_one, mul_one, bar_period hx,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; simp [coord_def,Z.area]; ring

def sigma (x : Z) : ℂ := T.s * theta T.tau (T.coord x) * T.q x x

/-- A symmetric gauge is uniquely determined by the diagonal. Halve a lift
in the source, so no choice of square roots in the target is needed. -/
theorem unique_symmetric_gauge :
    ∃! B : Bichar Pt ℂ, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = T.gauge x x := by
  let unit (B : Bichar Pt ℂ) (x y : Pt) : Additive ℂˣ :=
    Additive.ofMul (Units.mk0 (B x y) (B.ne_zero x y))
  let f (x : Pt) := unit T.gauge x x
  have law (x y : Pt) : f (x + y) + f (x - y) = (2 : ℕ) • (f x + f y) := by
    apply Additive.ext
    apply Units.ext
    change T.gauge (x + y) (x + y) * T.gauge (x - y) (x - y) =
      (T.gauge x x * T.gauge y y) ^ 2
    rw [Bichar.add_left, Bichar.add_right, Bichar.add_right, Bichar.sub_left,
      Bichar.sub_right, Bichar.sub_right]
    field_simp
  have zero : f 0 = 0 := by
    apply Additive.ext
    apply Units.ext
    exact T.gauge.zero_left 0
  have half (x : Pt) : ∃ t, x = t + t := by
    refine ⟨pr (Z.frac 2 x.up), ?_⟩
    rw [← map_add, ← two_nsmul, Z.nsmul_frac, pr_up]
  obtain ⟨P, ⟨add, symm, diag⟩, unique⟩ :=
    QuadraticDefect.unique_symmetric_diagonal law zero half
  let val (a : Additive ℂˣ) : ℂ := a.toMul
  let B : Bichar Pt ℂ := {
    toFun x y := val (P x y)
    nz x y := (P x y).toMul.ne_zero
    right x y z := congrArg val (add x y z)
    left x y z := by
      have left : P (x + y) z = P x z + P y z := by
        rw [symm (x + y), add, symm z x, symm z y]
      exact congrArg val left
  }
  refine ⟨B, ⟨fun x y => congrArg val (symm x y), fun x => congrArg val (diag x)⟩, ?_⟩
  rintro C ⟨hs, hd⟩
  have eq : unit C = P := by
    apply unique
    refine ⟨?_, ?_, ?_⟩
    · intro x y z
      apply Additive.ext
      apply Units.ext
      exact C.add_right x y z
    · intro x y
      apply Additive.ext
      apply Units.ext
      exact hs x y
    · intro x
      apply Additive.ext
      apply Units.ext
      exact hd x
  apply DFunLike.ext
  intro x
  funext y
  exact congrArg val (congrFun (congrFun eq x) y)

/-- The diagonal also determines the product of the two orders of the
bicharacter in the frame. -/
theorem sigma_frame_of_gauge_diagonal (B : Bichar Pt ℂ) (diag : ∀ x, B x x = T.gauge x x) :
    ({T with gauge := B} : Theta).sigma = T.sigma ∧
      ({T with gauge := B} : Theta).frame = T.frame := by
  let U := {T with gauge := B}
  have same (x : Z) : U.q x x = T.q x x := by
    exact congrArg (fun c =>
      Complex.exp (((Z.v x : ℂ) * T.coord x - Z.area (bar x) x) * (Real.pi * Complex.I)) * c)
      (diag (pr x))
  constructor
  · funext x
    exact congrArg (fun c => T.s * theta T.tau (T.coord x) * c) (same x)
  · apply DFunLike.ext
    intro x
    funext y
    have product (q : Bichar Z ℂ) :
        q x y * q y x = q (x + y) (x + y) / (q x x * q y y) := by
      rw [Bichar.add_left, Bichar.add_right, Bichar.add_right,
        eq_div_iff (mul_ne_zero (q.ne_zero _ _) (q.ne_zero _ _))]
      ring
    change U.q x y * U.q y x / T.lin x y = T.q x y * T.q y x / T.lin x y
    rw [product U.q, product T.q, same, same, same]

def psi (z x : Z) : ℂ := T.sigma (x + z) * phase z x

open PeriodPair

/-- x-coordinate ℘ (junk at origin). -/
def x (p : Pt) : ℂ := ℘[stdPair T.tau] (T.coord p.up) / T.s ^ 2

/-- y-coordinate ℘'/2 (junk at origin). -/
def y (p : Pt) : ℂ := ℘'[stdPair T.tau] (T.coord p.up) / (2 * T.s ^ 3)

/-- Unitary/gauge-corrected logarithmic derivative (junk at origin). -/
def zeta (p : Pt) : ℂ := (L T.tau (T.coord p.up) + 2 * Real.pi * Complex.I * Z.v p.up) / T.s

end Theta

/-- A sign on the period lattice. -/
def eps (x : Z) : ℂ := turn (Z.u x ^ 2 + Z.u x * Z.v x + Z.v x ^ 2)

def mult (l x : Z) : ℂ := eps l * phase l x

/-- Standard period multiplier in degree d. -/
def Period (d : ℤ) (f : Z → ℂ) : Prop := ∀ ⦃l⦄, pr l = 0 → ∀ x, f (l + x) = mult l x ^ d * f x

namespace Theta

variable (T : Theta)

open Classical in
/-- Leading coefficient of sigma, always nonzero. -/
def lead (x : Z) : ℂ := if pr x = 0 then eps x else T.sigma x

/--
Local change of trivialization at x with increment y.

Bilinear in (d,z); simple exact translation rules.
-/
def changeAt (d : ℤ) (z x y : Z) : ℂ := (T.q y y * T.frame x y) ^ d * (T.frame z y * phase z y)

/-- Local trace, based at x. -/
def trace (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) (t : ℂ) : ℂ :=
  f (x + T.chart.symm t) / T.changeAt d z x (T.chart.symm t)

def Hol (d : ℤ) (z : Z) (f : Z → ℂ) (x : Z) : Prop := AnalyticAt ℂ (T.trace d z f x) 0

/--
Theta section: holomorphic with given period multiplier.
d = degree, z = label on cover; meromorphic ratios of two such
sections with same d,z descend to the elliptic curve.
-/
structure Sec (d : ℤ) (z : Z) (f : Z → ℂ) : Prop where
  per : Period d f
  hol : ∀ x, T.Hol d z f x

/-- Meromorphic section, regular on S. -/
def Regular (d : ℤ) (z : Z) (S : Set Z) (f : Z → ℂ) : Prop :=
  ∃ k w g h, T.Sec (d + k) (z + w) g ∧ T.Sec k w h ∧ ∀ x ∈ S, h x ≠ 0 ∧ g x = f x * h x

end Theta

end OAI.NumberTheory.RankCircuits.EC
