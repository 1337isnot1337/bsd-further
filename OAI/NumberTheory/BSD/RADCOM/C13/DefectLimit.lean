/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C13.Sparse
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
open Filter Topology

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

structure Meter (A : Type*) where
  r : A → ℝ
  d : A → ℝ
  /-- Call parameter u uses the expression degree + u · rank. -/
  c : ℝ → A → ℝ

variable {A : Type*}

def Meter.sound (m : Meter A) (b : A) : Prop :=
  (∀ u, m.d b + u * m.r b ≤ m.c u b) ∧ Tendsto (fun u => m.c u b - u * m.r b) atTop (𝓝 (m.d b))

variable [AddCommGroup A] [Module ℚ A]

def back (f : A → ℝ) (b p : A) := f b + f (b - p - p) - 2 * f (b - p)

def Along (D : Set A) (p : A) (f : A → ℝ) : Prop :=
  ∀ ⦃b⦄, b ∈ D → ∀ ⦃s : ℚ⦄, 0 < s → d2 f b (s • p) (s • p) = 0

def Upward (D : Set A) (p : A) : Prop := ∀ ⦃b⦄, b ∈ D → ∀ ⦃s : ℚ⦄, 0 ≤ s → b + s • p ∈ D

private def LeftDiff (f : A → ℝ) (p v b : A) (δ : ℝ) : Prop :=
  Tendsto (fun t : ℚ => (diff f b v - diff f (b - t • p) v) / t) (𝓝[>] (0:ℚ)) (𝓝 δ)

/-- Data for the directional squeeze. -/
structure Squeeze (D : Set A) (L : Submodule ℚ A) (p v : A) (m k : Meter A) : Prop where
  stable : Stable D L
  vm : v ∈ L
  up : Upward D p
  down ⦃b⦄ : b ∈ D → ∃ s : ℚ, s < 0 ∧ b + s • p ∈ D
  ra : Along D p (fun x => m.r x + k.r x)
  da : Along D p (fun x => m.d x + k.d x)
  cut ⦃b⦄ : b ∈ D → m.sound b
  quot ⦃b⦄ : b ∈ D → k.sound b
  rk : FibreConst D L m.r
  growth ⦃b⦄ (hb : b ∈ D) (s : ℚ) : diff m.d b (s • v) = s * diff m.d b v
  inc ⦃b x⦄ (hb : b ∈ D) (hx : x ∈ L) : diff m.d (b + x) v = diff m.d b v
  mono ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s) : m.c u b ≤ m.c u (b + s • p)
  mono' ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s) : k.c u b ≤ k.c u (b + s • p)
  slow ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 ≤ s)
    : m.c u (b + s • v) ≤ m.c u b + diff m.d b (s • v)
  convex ⦃b⦄ (hb : b ∈ D) (u : ℝ) ⦃s : ℚ⦄ (hs : 0 < s) : 0 ≤ d2 (m.c u) b (s • p) (s • p)

/--
Backward row on mixed step has nonnegative defect bounded above by
the defects of the product of rows in pure directions.
-/
def MixedStep (D : Set A) (p v X : A) (m : Meter A) : Prop :=
  ∀ ⦃h : ℚ⦄,
    0 < h
      → ∀ b u,
        let L := (5 * h) • p
        let M := (5 / h) • v
        let J := h • p + X + h⁻¹ • v
        b - J - J ∈ D → b - M - M ∈ D → b - M - L - L ∈ D
          → 0 ≤ back (m.c u) b J ∧ back (m.c u) b J ≤ 2 * back (m.c u) (b - M) L + back (m.c u) b M

variable {D : Set A} {L : Submodule ℚ A} {p v b : A}

theorem Upward.mem (h : Upward D p) {s t : ℚ} (hs : b + s • p ∈ D) (hst : s ≤ t)
    : b + t • p ∈ D := by
  rw [← sub_add_cancel t s, add_smul, add_comm ((t - s) • p), ← add_assoc]
  exact h hs (sub_nonneg.mpr hst)

theorem Along.secant
    {f : A → ℝ} (h : Along D p f) (hu : Upward D p) (hb : b ∈ D) {s : ℚ} (hs : b + s • p ∈ D)
    : f (b + s • p) = f b + s * diff f b p := by
  have hs0 : b + min s 0 • p ∈ D := by
    rcases le_total s 0 with h | h
    · rwa [min_eq_left h]
    · simpa [min_eq_right h]
  have ha : MidAffine (min s 0) (fun t => f (b + t • p)) := by
    intro t y ht hy
    simp only [add_smul, ← add_assoc]
    have e := h (hu.mem hs0 ht) hy
    unfold d2 diff at e
    linear_combination -e
  simpa [diff] using ha.eq_zero (min_le_right ..) (min_le_left ..)

namespace Squeeze

variable {m k : Meter A} (w : Squeeze D L p v m k)
include w

/-- After subtracting the free gain, the bounds do not depend on the free width t. -/
private theorem free_bounds (hb : b ∈ D) {t : ℚ} (ht : 0 ≤ t) (u : ℝ) :
    m.c u (b + t • v) - t * diff m.d b v ∈ Set.Icc (m.d b + u * m.r b) (m.c u b) := by
  rw [← w.growth hb]
  constructor
  · have hv := L.smul_mem t w.vm
    have lower := (w.cut (w.stable hb hv)).1 u
    rw [w.rk hb hv] at lower
    unfold diff
    linear_combination lower
  · exact sub_le_iff_le_add.mpr (w.slow hb u ht)

private theorem sandwich
    (hb : b ∈ D) {s : ℚ} (sp : 0 ≤ s) (hs : b - s • p ∈ D) {t : ℚ} (tp : 0 ≤ t) (u : ℝ)
    : let Md := diff (fun x => m.d x + k.d x) b p
      let Mr := diff (fun x => m.r x + k.r x) b p
      m.c u (b - s • p + t • v) - t * diff m.d (b - s • p) v - u * m.r b ∈ Set.Icc
        (m.d b + k.d b - (k.c u b - u * k.r b) - (s * Md + u * s * Mr)) (m.c u b - u * m.r b) := by
  have bounds := w.free_bounds hs tp u
  have hb' : b + -s • p ∈ D := by simpa [sub_eq_add_neg] using hs
  have md := w.da.secant w.up hb hb'
  have mr := w.ra.secant w.up hb hb'
  rw [neg_smul, ← sub_eq_add_neg, Rat.cast_neg] at md mr
  constructor
  · have hi := (w.quot hs).1 u |>.trans (w.mono' hs u sp)
    rw [sub_add_cancel] at hi
    linear_combination hi + bounds.1 - md - u * mr
  · have lo := w.mono hs u sp
    rw [sub_add_cancel] at lo
    exact sub_le_sub (bounds.2.trans lo) le_rfl

/-- Large positive twists make the growth coefficient midpoint convex. -/
private theorem exists_leftDiff (hb : b ∈ D) : ∃ δ, LeftDiff m.d p v b δ := by
  obtain ⟨s, sp, hb'⟩ := w.down hb
  have cv : MidConvex s (fun t => diff m.d (b + t • p) v) := by
    intro x y hx hy
    let a := b + x • p
    let a' := a + y • p
    have ha : a ∈ D := w.up.mem hb' hx
    have ha' := w.up ha hy.le
    simp only [add_smul, ← add_assoc]
    rw [← sub_nonpos]
    -- At call parameter zero the bounds only involve the cut itself.
    apply rat_slope_nonpos _ (m.c 0 a + m.c 0 (a' + y • p) - 2 * m.d a')
    intro t ht
    have mid := (w.free_bounds ha' ht.le 0).1
    rw [zero_mul, add_zero] at mid
    have cv := w.convex (w.stable ha (L.smul_mem t w.vm)) 0 hy
    unfold d2 diff at cv
    rw [add_right_comm a, add_right_comm (a + _)] at cv
    linear_combination (w.free_bounds ha ht.le 0).2 + (w.free_bounds (w.up ha' hy.le) ht.le 0).2
      + cv + 2 * mid
  simpa [LeftDiff, sub_eq_add_neg] using cv.left_deriv sp

local notation "l" => 𝓝[>] (0:ℚ)

private theorem eventually_near (hb : b ∈ D) : ∀ᶠ u in 𝓝 (0:ℚ), b - u • p ∈ D := by
  obtain ⟨s, sp, hb'⟩ := w.down hb
  filter_upwards [gt_mem_nhds (neg_pos.mpr sp)] with u hu
  have hb'' := w.up.mem hb' (show s ≤ -u from le_neg.mpr hu.le)
  rwa [neg_smul, ← sub_eq_add_neg] at hb''

private theorem leftDiff_add {δ : ℝ} (hδ : LeftDiff m.d p v b δ) (hb : b ∈ D) {x : A} (hx : x ∈ L)
    : LeftDiff m.d p v (b + x) δ := by
  refine hδ.congr' ?_
  filter_upwards [(w.eventually_near hb).filter_mono nhdsWithin_le_nhds] with t hb''
  rw [w.inc hb hx, show b + x - t • p = b - t • p + x by abel, w.inc hb'' hx]

omit w

/-- Delay the marker by σh and increase the unrestricted width by θ/h. -/
private def shifted (p v b x : A) (σ θ h : ℚ) := b + x - (σ * h) • p + (θ / h) • v

/-- Use step t² and twist 1/t as t tends to zero from the right.
The marker delay σt² and its product σt with the twist both vanish. -/
private theorem scaled_lag {σ : ℚ} (hs : 0 < σ) :
    Tendsto (fun t : ℚ => σ * t ^ 2) l l := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have small : Tendsto (fun t : ℚ => t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (small.pow 2).const_mul σ
  · exact eventually_mem_nhdsWithin.mono fun _ ht => mul_pos hs (pow_pos ht _)

include w

private theorem centered (hb : b ∈ D) {σ θ : ℚ} (hs : 0 < σ) (ht : 0 ≤ θ)
    (near : ∀ᶠ t in l, b - (σ * t ^ 2) • p ∈ D)
    : Tendsto
      (fun t : ℚ =>
        m.c (t : ℝ)⁻¹ (b - (σ * t ^ 2) • p + (θ / t ^ 2) • v)
          - ((θ / t ^ 2 : ℚ) : ℝ) * diff m.d (b - (σ * t ^ 2) • p) v - (t : ℝ)⁻¹ * m.r b)
      l (𝓝 (m.d b)) := by
  have cast : Tendsto (fun t : ℚ => (t : ℝ)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Rat.continuous_coe_real.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun _ hp => Rat.cast_pos.mpr hp
  have twist := tendsto_inv_nhdsGT_zero.comp cast
  have small := cast.mono_right nhdsWithin_le_nhds
  let Md := diff (fun a => m.d a + k.d a) b p
  let Mr := diff (fun a => m.r a + k.r a) b p
  have penalty : Tendsto (fun t : ℚ => σ * (t : ℝ) ^ 2 * Md + σ * (t : ℝ) * Mr) l (𝓝 0) := by
    simpa using (((small.pow 2).const_mul (σ : ℝ)).mul_const Md).add
      ((small.const_mul (σ : ℝ)).mul_const Mr)
  have lower := (tendsto_const_nhds (x := m.d b + k.d b)).sub ((w.quot hb).2.comp twist)
  have lo := lower.sub penalty
  rw [add_sub_cancel_right, sub_zero] at lo
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo ((w.cut hb).2.comp twist)
  · filter_upwards [near, pos] with t hz hp
    have bound := (w.sandwich hb (mul_nonneg hs.le (sq_nonneg t)) hz
      (div_nonneg ht (sq_nonneg t)) (t : ℝ)⁻¹).1
    have scale : (t : ℝ)⁻¹ * ((σ * t ^ 2 : ℚ) : ℝ) = σ * (t : ℝ) := by
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [Rat.cast_mul, Rat.cast_pow, mul_left_comm, sq, inv_mul_cancel_left₀ ht0]
    rw [scale, Rat.cast_mul, Rat.cast_pow] at bound
    exact bound
  · filter_upwards [near] with t hz
    exact (w.sandwich hb (mul_nonneg hs.le (sq_nonneg t)) hz (div_nonneg ht (sq_nonneg t)) _).2

/-- The same rank and linear growth terms can be removed at every vertex. -/
private theorem expansion
    {δ : ℝ} (hδ : LeftDiff m.d p v b δ) (hb : b ∈ D) {x : A} (hx : x ∈ L)
    {σ θ : ℚ} (hs : 0 < σ) (ht : 0 ≤ θ)
    : (∀ᶠ t in l, shifted p v b x σ θ (t ^ 2) ∈ D) ∧
      Tendsto (fun t : ℚ => m.c (t : ℝ)⁻¹ (shifted p v b x σ θ (t ^ 2))
        - ((θ / t ^ 2 : ℚ) : ℝ) * diff m.d b v - (t : ℝ)⁻¹ * m.r b)
      l (𝓝 (m.d (b + x) - θ * (σ * δ))) := by
  have hy := w.stable hb hx
  have sh := scaled_lag hs
  have near := (sh.mono_right nhdsWithin_le_nhds).eventually (w.eventually_near hy)
  refine ⟨near.mono fun _ hz => w.stable hz (L.smul_mem _ w.vm), ?_⟩
  have center := w.centered hy hs ht near
  rw [← w.inc hb hx, ← w.rk hb hx]
  refine (center.sub (((w.leftDiff_add hδ hb hx).comp sh).const_mul _ |>.const_mul _)).congr' ?_
  filter_upwards with t
  dsimp only [Function.comp_apply, shifted]
  push_cast
  rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ (by exact_mod_cast hs.ne' : (σ : ℝ) ≠ 0)]
  ring

private theorem q_eq
    {δ : ℝ} (hδ : LeftDiff m.d p v b δ) (hb : b ∈ D)
    {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m) :
    q m.d b X X = δ := by
  -- Start one lag back so all seven vertices use the same left derivative.
  let x := X + X
  have xx : x ∈ L := L.add_mem hx hx
  have pt {a : A} (ha : a ∈ L) (σ θ : ℚ) (hs : 0 < σ) (ht : 0 ≤ θ) :=
    w.expansion hδ hb ha hs ht
  -- Subtracting the mixed step changes (a, σ, θ) to (a - X, σ + 1, θ - 1).
  have z := (pt xx 1 10 (by decide) (by decide)).2
  have y := (pt xx 1 5 (by decide) (by decide)).2
  have endJ := pt L.zero_mem 3 8 (by decide) (by decide)
  have endP := pt xx 11 5 (by decide) (by decide)
  have endV := pt xx 1 0 (by decide) le_rfl
  have mixed := (z.add endJ.2).sub ((pt hx 2 9 (by decide) (by decide)).2.const_mul 2)
  have pureP := (y.add endP.2).sub ((pt xx 6 5 (by decide) (by decide)).2.const_mul 2)
  have pureV := (z.add endV.2).sub (y.const_mul 2)
  have pass {f g : ℚ → ℝ} {a c : ℝ} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 c))
      (h : ∀ᶠ t in l, 0 ≤ f t ∧ f t ≤ g t) : 0 ≤ a ∧ a ≤ c :=
    ⟨ge_of_tendsto hf (h.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hf hg (h.mono fun _ h => h.2)⟩
  have lim := pass mixed ((pureP.const_mul 2).add pureV) (by
    have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
    filter_upwards [pos, endJ.1, endV.1, endP.1] with r hr a c d
    let t := r ^ 2
    have tp : 0 < t := pow_pos hr _
    let Z := shifted p v b x 1 10 t
    let J := t • p + X + t⁻¹ • v
    let V := (5/t) • v
    let P := (5*t) • p
    have mJ : Z - J = shifted p v b X 2 9 t := by unfold Z J shifted x; module
    have eJ : Z - J - J = shifted p v b 0 3 8 t := by unfold Z J shifted x; module
    have mV : Z - V = shifted p v b x 1 5 t := by unfold Z V shifted; module
    have eV : Z - V - V = shifted p v b x 1 0 t := by unfold Z V shifted; module
    have mP : Z - V - P = shifted p v b x 6 5 t := by unfold Z V P shifted; module
    have eP : Z - V - P - P = shifted p v b x 11 5 t := by unfold Z V P shifted; module
    have h := mix (h := t) tp Z (r : ℝ)⁻¹
      (eJ.symm ▸ a) (eV.symm ▸ c) (eP.symm ▸ d)
    dsimp only [back] at h
    rw [eP, mP, eJ, mJ, eV, mV] at h
    unfold Z t at h
    push_cast
    exact ⟨by linear_combination h.1, by linear_combination h.2⟩)
  push_cast at lim
  rw [show b + x = b + X + X from (add_assoc ..).symm, add_zero] at lim
  unfold q d2 diff
  have eq := lim.1.antisymm (by linear_combination lim.2)
  linear_combination eq / 2

theorem good_dir {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m) : GoodDir D L m.d X := by
  intro b y hb hy
  obtain ⟨δ, hδ⟩ := w.exists_leftDiff hb
  have e :=
    (w.q_eq (w.leftDiff_add hδ hb hy) (w.stable hb hy) hx mix).trans (w.q_eq hδ hb hx mix).symm
  unfold q at e
  linear_combination -2*e

theorem q_eq_unit
    {X : A} (hx : X ∈ L) (mix : MixedStep D p v X m)
    (ha : Along D p (fun b => diff m.d b v)) (hb : b ∈ D)
    : q m.d b X X = diff m.d (b + p) v - diff m.d b v := by
  refine w.q_eq ?_ hb hx mix
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [show ∀ᶠ t in l, 0 < t from self_mem_nhdsWithin,
    (w.eventually_near hb).filter_mono nhdsWithin_le_nhds] with t tp ht
  have h := ha.secant w.up hb (show b + -t • p ∈ D by rwa [neg_smul, ← sub_eq_add_neg])
  rw [neg_smul, ← sub_eq_add_neg, Rat.cast_neg] at h
  apply (eq_div_iff (by exact_mod_cast tp.ne')).mpr
  unfold diff at *
  linear_combination h

end Squeeze

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
