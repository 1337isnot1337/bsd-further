/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic
import OAI.NumberTheory.BSD.RADCOM.Darboux
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rank of single cones from basic (exp-slope) upper bound

Lower via directness; includes shortened assertion needed for touch rank.
Integrate across the fixed band first. The resulting density decreases with height,
so the slow price at each floor bounds the vertical increment by a left rectangle.
Exact rank then recovers horizontal splitting.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single

variable
  {Λ L : Type*} [Lattice L] [SupSet L] [InfSet L]
  {F : Frame Λ L} {r : L → ℝ} {B : Box} {m a c : ℝ} (f : F.Regular B r m a c)

namespace Frame.Regular
variable {P : Price} {d : ℝ} {D : Cell}

/--
If positive fraction, approach it using constant horizontal depth z
and total vertical depth Y, spread over many rectangles.
-/
private theorem fill
    {x : ℝ × ℝ} {k : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : d ≤ a / 2) (pf : 0 < P.frac (a - d) c x)
    (hk : k < m * (d / a + (a - d) / a * P.frac (a - d) c x))
    : ∃ n : ℕ, ∃ y z : ℝ,
      0 ≤ y ∧ y ≤ a / 2 ∧ 0 ≤ z ∧ Real.exp x.1 * y + z < min (P.surplus x) (cap (a - d) c x.1)
        ∧ Real.exp x.1 * (n * y) < Real.exp x.1 * (a - d) + c
        ∧ k < m * (d / a + n * (y / a * (z / c))) := by
  have a' : 0 < a - d := by linarith only [ha,hd]
  have cap' := cap_pos a' hc x.1
  have s' : 0 < P.surplus x := by
    by_contra! q
    rw [Price.frac, Price.q, max_eq_right q, zero_div] at pf
    exact not_lt_of_ge (min_le_right _ _) pf
  let z₀ := min (P.surplus x) (cap (a - d) c x.1)
  let Y₀ := (Real.exp x.1 * (a - d) + c) / Real.exp x.1
  have fz : P.frac (a - d) c x = z₀ / cap (a - d) c x.1 := by
    rw [Price.frac, Price.q, max_eq_left s'.le, min_comm]
    nth_rw 1 [← div_self cap'.ne']
    rw [min_div_div_right cap'.le]
  -- Divide Y₀ into n + 1 equal parts and leave one part unused.
  -- Each rectangle pays for its vertical depth y and leaves a further margin y.
  let z (y : ℝ) := z₀ - Real.exp x.1 * y - y
  let value (y : ℝ) := m * (d / a + (Y₀ - y) / a * (z y / c))
  have hk' : k < value 0 := by
    apply hk.trans_eq
    simp only [value, z, mul_zero, sub_zero, fz]
    unfold Y₀ cap harm
    field_simp
  have hz : 0 < z 0 := by
    simpa only [z, mul_zero, sub_zero] using (show 0 < z₀ from lt_min s' cap')
  have cz : Continuous z := by
    unfold z
    fun_prop
  have cv : Continuous value := by
    unfold value
    fun_prop
  have lim : Tendsto (fun n : ℕ => Y₀ / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have good : ∀ᶠ y in 𝓝 (0 : ℝ), k < value y ∧ 0 < z y ∧ y < a / 2 := by
    filter_upwards [cv.continuousAt (x := 0) (lt_mem_nhds hk'),
      cz.continuousAt (x := 0) (lt_mem_nhds hz), gt_mem_nhds (half_pos ha)]
      with y ky zy ya using ⟨ky, zy, ya⟩
  obtain ⟨n, kn, zn, yn⟩ := (lim.eventually good).exists
  let y := Y₀ / (n + 1 : ℝ)
  have hy : 0 < y := by
    unfold y Y₀
    positivity
  have total : n * y = Y₀ - y := by
    rw [eq_sub_iff_add_eq, ← add_one_mul]
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨n, y, z y, hy.le, yn.le, zn.le, ?_, ?_, ?_⟩
  · change Real.exp x.1 * y + (z₀ - Real.exp x.1 * y - y) < z₀
    linarith only [hy]
  · rw [total]
    exact (lt_div_iff₀' (Real.exp_pos x.1)).mp (sub_lt_self Y₀ hy)
  · rw [← mul_assoc (n : ℝ), ← mul_div_assoc (n : ℝ), total]
    exact kn

variable (direct : F.Direct B r m a c)
include f direct

private theorem shortened_aux
    (hD : D.box ≤ B) (hp : P.Valid D.band)
    {U : Set Λ} (hu : U.Infinite)
    (test : Λ → ℝ → ℝ → Prop) (ht : ∀ g ∈ U, ∀ y z, test g y z)
    (g : Λ) (hd : 0 ≤ d) (hd' : d ≤ a / 2)
    : m * (D.area * (d / a) + ((a - d) / a) * D.integral (P.frac (a - d) c))
      ≤ F.amount r (fun A => F.slab .vert g d A ⊓ F.span P test A) D := by
  have a' : 0 < a - d := by linarith only [f.a_pos, hd']
  have con := (hp.frac a' f.c_pos).const_mul ((a - d) / a)
  rw [← D.integral_const, ← D.integral_const_mul,
    ← D.integral_add continuousOn_const con.continuousOn, ← D.integral_const_mul]
  refine Cell.integral_le_of_local ?_ (((con.const_add _).const_mul _).continuousOn) ?_
  · intro E L R hE
    exact Grid.amount_super f.grid f.val (f.nested_slab.inf f.nested_span)
      (Box.le_cell.mpr (hE.1.trans hD))
  intro x _ k hk
  rcases (Price.frac_nonneg (P := P) (x := x) a' f.c_pos).eq_or_lt with h | h
  · rw [← h, mul_zero, add_zero] at hk
    refine ⟨_, univ_mem, ?_⟩
    intro E hE _ _
    apply le_trans _
      (Grid.amount_anti f.grid f.val (f.nested_slab.inf f.nested_span) f.nested_slab (hE.1.trans hD)
        inf_le_left)
    rw [f.amount_short_slab direct (hE.1.trans hD) hd hd', mul_comm m, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk.le E.area_nonneg
  obtain ⟨n, y, z, y0, ya, z0, he, hy, hk'⟩ := fill f.a_pos f.c_pos hd' h hk
  obtain ⟨s, sub, card⟩ := (hu.sdiff (finite_singleton g)).exists_subset_card_eq n
  have ng : g ∉ s := fun h => (sub h).2 rfl
  have e₁
      : ∀ᶠ x' in 𝓝 x, Real.exp x'.1 * y + z <
        min (P.surplus x') (cap (a-d) c x'.1) :=
    ContinuousAt.eventually_lt (by fun_prop)
      (hp.surplus.min ((continuous_cap a' f.c_pos).comp continuous_fst)).continuousAt he
  have e₂ : ∀ᶠ x' in 𝓝 x, Real.exp x'.1 * (n * y) < Real.exp x'.1 * (a-d) + c :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) hy
  refine ⟨_, e₁.and e₂, ?_⟩
  intro E hE _ hsub
  have pt {t} (ht : t ∈ E.cc) : (t, E.h) ∈ E.closed := ⟨ht, E.u_le, le_rfl⟩
  have pk : Pack E.band a c d s (fun _ => y) (fun _ => z) := by
    refine ⟨hd, hd', fun _ _ => y0, fun _ _ => ya, fun _ _ => z0, ?_, ?_⟩
    · intro t ht _ _
      exact (hsub (pt ht)).1.le.trans (min_le_right _ _)
    · intro t ht
      rw [Finset.sum_const, card, nsmul_eq_mul]
      exact (hsub (pt ht)).2.le
  have pd : Paid P y z E.box := ⟨y0, z0, fun t ht => (hsub (pt ht)).1.le.trans (min_le_left _ _)⟩
  have hb := hE.1.trans hD
  have le : F.span P test E.box ≤ F.pack s (fun _ => y) (fun _ => z) E.box := by
    rw [f.pack_eq hb]
    exact le_fmeet (f.span_le_hi hb) fun i hi => f.span_le_rect hb le_rfl (ht i (sub hi).1 ..) pd
  refine le_trans ?_
    (Grid.amount_anti f.grid f.val (f.nested_slab.inf f.nested_span)
      (f.nested_slab.inf f.nested_pack) hb (inf_le_inf le_rfl le))
  rw [direct hb pk ng, Finset.sum_const, card, nsmul_eq_mul, mul_comm m, mul_assoc]
  exact mul_le_mul_of_nonneg_left hk'.le E.area_nonneg

private theorem lower_aux
    (hD : D.box ≤ B) (hp : P.Valid D.band)
    {U : Set Λ} (hu : U.Infinite)
    (test : Λ → ℝ → ℝ → Prop) (ht : ∀ g ∈ U, ∀ y z, test g y z)
    : m * D.integral (P.frac a c) ≤ F.amount r (F.span P test) D := by
  obtain ⟨g, _⟩ := hu.nonempty
  have h := f.shortened_aux direct hD hp hu test ht g le_rfl (half_pos f.a_pos).le
  rw [zero_div, mul_zero, zero_add, sub_zero, div_self f.a_pos.ne', one_mul, Grid.amount,
      Grid.onCell, f.slab_zero hD, inf_eq_right.mpr (f.span_le_hi hD)]
    at h
  exact h

variable [Infinite Λ]

theorem lower (hD : D.box ≤ B) (hp : P.Valid D.band)
    : m * D.integral (P.frac a c) ≤ F.amount r (F.cone P) D :=
  f.lower_aux direct hD hp infinite_univ _ (by simp)

theorem touch_upper
    (hD : D.box ≤ B) (hp : P.Valid D.band) (g : Λ)
    (rank : F.amount r (F.cone P) D = m * D.integral (P.frac a c)) (hd : 0 ≤ d) (hd' : d ≤ a / 2)
    (hq : ∀ x ∈ D.closed, P.q x ≤ cap a c x.1 / 2)
    : r (F.box D.floor) - r (F.touch P .vert g d D)
      ≤ m * D.integral (touchDensity P .vert d a c) := by
  have e
      : m * (D.area * (d / a) + ((a - d) / a) * D.integral (P.frac (a - d) c))
        ≤ F.amount r (fun A => F.cone P A ⊓ F.slab .vert g d A) D := by
    simp_rw [inf_comm (F.cone P _)]
    exact f.shortened_aux direct hD hp infinite_univ _ (by simp) g hd hd'
  rw [f.amount_cone_inter_slab hD, rank, f.amount_short_slab direct hD hd hd',
      ← frac_diff_vert_integral hp f.a_pos f.c_pos hd' hq]
    at e
  linarith only [e]

end Frame.Regular

namespace Frame

/-- Band exactness premise. -/
def ConeSplit (F : Frame Λ L) (B : Box) : Prop :=
  ∀ ⦃P : Price⦄ ⦃A L R : Box⦄,
    A ≤ B → P.Valid A.band → A.Bin L R → F.cone P L ⊓ F.cone P R = F.cone P A

/-- Only need the basic upper rank bound on boxes. -/
def ExpUpper (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃P : Price⦄ ⦃A : Box⦄,
    A ≤ B → P.Valid A.band → P.slope = Real.exp
      → r F.hi - r (F.cone P A) ≤ m * A.cell.integral (P.frac a c)

/-- Cone rank at all prices. -/
def Rank (F : Frame Λ L) (B : Box) (r : L → ℝ) (m a c : ℝ) : Prop :=
  ∀ ⦃D : Cell⦄,
    D.box ≤ B
      → ∀ ⦃P : Price⦄, P.Valid D.band → F.amount r (F.cone P) D = m * D.integral (P.frac a c)

namespace Regular
variable {P : Price} {D : Cell} {A : Box}
include f

private theorem split_valuation {L R : Box} (hA : A ≤ B) (s : A.Bin L R) :
    r (F.cone P L ⊓ F.cone P R) + r F.hi = r (F.cone P L) + r (F.cone P R) := by
  have lh := f.nested_cone (P := P) |>.bound (s.left.trans hA)
  have rh := f.nested_cone (P := P) |>.bound (s.right.trans hA)
  have sup : F.cone P L ⊔ F.cone P R = F.hi :=
    (sup_le lh.2 rh.2).antisymm <| (f.grid.split_sup hA s).ge.trans (sup_le_sup lh.1 rh.1)
  rw [← sup]
  exact f.val.val (f.nested_cone.mem f.grid (s.left.trans hA))
    (f.nested_cone.mem f.grid (s.right.trans hA))

theorem split_cost
    (split : F.ConeSplit B) {L R : Box} (hA : A ≤ B) (hp : P.Valid A.band) (s : A.Bin L R)
    : r (F.cone P A) + r F.hi = r (F.cone P L) + r (F.cone P R) := by
  rw [← split hA hp s]
  exact f.split_valuation hA s

private theorem box_rank (rank : F.Rank B r m a c) (hA : A ≤ B) (hp : P.Valid A.band) :
    r F.hi - r (F.cone P A) = m * A.cell.integral (P.frac a c) := by
  rw [← rank (D := A.cell) hA hp]
  exact (f.nested_cone.amount_cell f.grid hA).symm

/-- Horizontal additivity forces the meet to have the rank of the whole cone. -/
theorem split_of_rank (rank : F.Rank B r m a c) : F.ConeSplit B := by
  intro P A L R hA hp s
  have split : A.cell.HSplit L.cell R.cell := ⟨s, rfl, rfl⟩
  have cost := f.box_rank rank hA hp
  rw [split.split.integral_add (hp.frac f.a_pos f.c_pos).continuousOn, mul_add,
    ← f.box_rank rank (s.left.trans hA) (hp.mono s.band.left),
    ← f.box_rank rank (s.right.trans hA) (hp.mono s.band.right)] at cost
  have left := f.nested_cone (P := P) |>.mem f.grid (s.left.trans hA)
  have right := f.nested_cone (P := P) |>.mem f.grid (s.right.trans hA)
  have le : F.cone P A ≤ F.cone P L ⊓ F.cone P R :=
    le_inf (f.nested_cone.anti s.left hA) (f.nested_cone.anti s.right hA)
  symm
  apply f.isRank.eq_of_le (f.nested_cone.mem f.grid hA) (inf_mem_Icc left right) le
  linarith only [cost, f.split_valuation (P := P) hA s]

theorem amount_le_inc (hD : D.box ≤ B)
    : F.amount r (F.cone P) D ≤ r (F.cone P D.floor) - r (F.cone P D.box) := by
  have hA := D.floor_le.trans hD
  have floor := f.nested_cone (P := P) |>.bound hA
  have box := f.nested_cone (P := P) |>.mem f.grid hD
  rw [← rankGap_of_ge r (f.nested_cone.anti D.floor_le hD)]
  exact f.val.gap_mono (f.grid.bound hA) box (f.nested_cone.mem f.grid hA) box floor.1 le_rfl

omit f in
private def slow (P : Price) (u : ℝ) : Price :=
  ⟨fun t => P.level t - (P.slope t - Real.exp t) * u, Real.exp⟩

omit f in
private theorem slow_valid {I : Band} (hp : P.Valid I) (u : ℝ) : (slow P u).Valid I := ⟨
  hp.level.sub ((hp.slope.sub Real.continuous_exp).mul continuous_const),
  Real.continuous_exp,
  fun _ _ => le_rfl
⟩

private theorem compare_inc (hD : D.box ≤ B) (hp : P.Valid D.band)
    : r (F.cone P D.floor) - r (F.cone P D.box)
      ≤ r (F.cone (slow P D.u) D.floor) - r (F.cone (slow P D.u) D.box) := by
  let Q := slow P D.u
  have hA := D.floor_le.trans hD
  have p := f.nested_cone (P := P) |>.mem f.grid hA
  have q := f.nested_cone (P := Q) |>.mem f.grid hD
  have le₁ : F.cone P D.floor ≤ F.cone Q D.floor := by
    refine f.le_span hA p.2 ?_
    intro g y z _ C le paid
    refine f.cone_le_rect hA le ⟨paid.y_nonneg, paid.z_nonneg, fun t ht => ?_⟩
    apply le_trans (paid.le t ht)
    have l := hp.le t (Band.cc_mono le.1 ht)
    have v : C.h ≤ D.u := le.2
    unfold Price.surplus Q slow
    dsimp
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  have le₂ : F.cone P D.floor ⊓ F.cone Q D.box ≤ F.cone P D.box := by
    refine f.le_span hD (inf_le_of_left_le p.2) ?_
    intro g y z _ C le paid
    rcases le_total C.h D.u with v | v
    · exact inf_le_of_left_le (f.cone_le_rect hA ⟨le.1, v⟩ paid)
    refine inf_le_of_right_le (f.cone_le_rect hD le ⟨paid.y_nonneg, paid.z_nonneg, fun t ht => ?_⟩)
    apply le_trans (paid.le t ht)
    have l := hp.le t (Band.cc_mono le.1 ht)
    unfold Price.surplus Q slow
    dsimp
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr v)]
  -- The new tests above the floor cost at most the gap to the slower cone.
  calc
    _ ≤ rankGap r (F.cone P D.floor) (F.cone Q D.box) :=
      sub_le_sub_left (f.val.mono (inf_mem_Icc p q) (f.nested_cone.mem f.grid hD) le₂) _
    _ ≤ rankGap r (F.cone Q D.floor) (F.cone Q D.box) :=
      f.val.gap_mono p q (f.nested_cone.mem f.grid hA) q le₁ le_rfl
    _ = _ := rankGap_of_ge r (f.nested_cone.anti D.floor_le hD)

open MeasureTheory

omit f in
/-- Integrate each horizontal slice of the half-open cell before integrating in height. -/
private theorem integral_by_height {q : ℝ × ℝ → ℝ} (D : Cell) (hq : Continuous q) :
    D.integral q = ∫ y in D.u..D.h, ∫ t in D.oc, q (t, y) := by
  have int : IntegrableOn q D.half := Cell.integrableOn_half hq.continuousOn
  rw [Cell.integral, intervalIntegral.integral_of_le D.u_le]
  unfold IntegrableOn at int
  rw [Cell.half, Measure.volume_eq_prod, ← Measure.prod_restrict] at int ⊢
  exact integral_prod_symm q int

private theorem band_anti (hp : P.Valid D.band) :
    AntitoneOn (fun y => m * ∫ t in D.oc, P.frac a c (t, y)) (Icc D.u D.h) := by
  have int (y : ℝ) : IntegrableOn (fun t => P.frac a c (t, y)) D.oc :=
    ((hp.frac f.a_pos f.c_pos).comp
      (continuous_id.prodMk (continuous_const (y := y)))).integrableOn_Ioc
  intro x _ y _ hxy
  apply mul_le_mul_of_nonneg_left _ f.mass.nonneg
  refine setIntegral_mono_on (int y) (int x) measurableSet_Ioc ?_
  intro t ht
  have le := hp.anti (Band.oc_subset_cc ht) hxy
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_right (max_le_max le le_rfl) (cap_pos f.a_pos f.c_pos t).le)

variable [Infinite Λ]
variable (direct : F.Direct B r m a c) (exp : F.ExpUpper B r m a c)
include direct exp

private theorem slow_inc (hD : D.box ≤ B) (hp : P.Valid D.band)
    : r (F.cone P D.floor) - r (F.cone P D.box) ≤ m * D.integral ((slow P D.u).frac a c) := by
  refine le_trans (f.compare_inc hD hp) ?_
  have hq := slow_valid hp D.u
  have b := exp hD hq rfl
  have l := f.lower direct (D := D.floor.cell) (D.floor_le.trans hD) hq
  rw [f.nested_cone.amount_cell f.grid (D.floor_le.trans hD)] at l
  have s : D.box.cell.VSplit D.floor.cell D := ⟨rfl, rfl, rfl⟩
  rw [s.split.integral_add (hq.frac f.a_pos f.c_pos).continuousOn] at b
  linarith only [l,b]

/-- The slow price agrees with P on the floor and decreases above it. -/
private theorem floor_bound (hD : D.box ≤ B) (hp : P.Valid D.band) :
    r (F.cone P D.floor) - r (F.cone P D.box) ≤
      (D.h - D.u) * (m * ∫ t in D.oc, P.frac a c (t, D.u)) := by
  let q (x : ℝ × ℝ) := P.frac a c (x.1, D.u)
  have con : Continuous q :=
    (hp.frac f.a_pos f.c_pos).comp (continuous_fst.prodMk continuous_const)
  have hq := slow_valid hp D.u
  have bound : D.integral ((slow P D.u).frac a c) ≤ D.integral q := by
    refine Cell.integral_mono (hq.frac f.a_pos f.c_pos).continuousOn con.continuousOn ?_
    intro x hx
    have le : (slow P D.u).surplus x ≤ P.surplus (x.1, D.u) := by
      refine (hq.anti hx.1 hx.2.1).trans_eq ?_
      simp only [Price.surplus, slow]
      ring
    exact min_le_min le_rfl
      (div_le_div_of_nonneg_right (max_le_max le le_rfl) (cap_pos f.a_pos f.c_pos _).le)
  refine (f.slow_inc direct exp hD hp).trans ?_
  refine (mul_le_mul_of_nonneg_left bound f.mass.nonneg).trans_eq ?_
  rw [integral_by_height D con]
  simp only [q, intervalIntegral.integral_const, smul_eq_mul]
  exact mul_left_comm _ _ _

private theorem inc (hD : D.box ≤ B) (hp : P.Valid D.band) :
    r (F.cone P D.floor) - r (F.cone P D.box) ≤ m * D.integral (P.frac a c) := by
  let cost (y : ℝ) := r (F.cone P (D.band.box y))
  have cmp := Darboux.endpoint_iff (F := cost) (f.band_anti (D := D) hp)
    (g := fun _ => 0) (fun _ _ _ _ _ => le_rfl)
  simp only [sub_zero] at cmp
  rw [integral_by_height D (hp.frac f.a_pos f.c_pos), ← intervalIntegral.integral_const_mul]
  have at_height (E : Cell) (band : E.band = D.band) :
      cost E.u - cost E.h = r (F.cone P E.floor) - r (F.cone P E.box) := by
    unfold cost
    rw [← band, show E.band.box E.u = E.floor from E.floor.box_h, E.box.box_h]
  rw [← at_height D rfl]
  refine cmp.mp ?_ D.u D.h le_rfl D.u_le le_rfl
  intro x y hx hxy hy
  have hx0 := D.u_nonneg.trans hx
  let E : Cell := ⟨⟨D.band, y, hx0.trans hxy⟩, x, hx0, hxy⟩
  have sub : E.box ≤ D.box := ⟨le_rfl, hy⟩
  change cost E.u - cost E.h ≤ _
  rw [at_height E rfl]
  exact f.floor_bound direct exp (sub.trans hD) hp

omit exp in
/-- The exponential upper bound suffices at every valid slope by vertical subdivision. -/
theorem exp_iff : F.ExpUpper B r m a c ↔ F.Rank B r m a c := by
  constructor
  · intro upper D hD P hp
    exact ((f.amount_le_inc hD).trans (f.inc direct upper hD hp)).antisymm (f.lower direct hD hp)
  · intro rank P A hA hp _
    exact (f.box_rank rank hA hp).le

theorem rank_of_exp (split : F.ConeSplit B) : F.Rank B r m a c :=
  -- Keep the named argument for callers of the earlier implication.
  let _ := split
  (f.exp_iff direct).mp exp

omit [Infinite Λ] exp in
theorem generation
    (rank : F.Rank B r m a c) (hA : A ≤ B) (hp : P.Valid A.band) {U : Set Λ} (hu : U.Infinite)
    : F.span P (fun g _ _ => g ∈ U) A = F.cone P A := by
  have e :=
    (rank (D := A.cell) hA hp).trans_le (f.lower_aux direct hA hp hu (fun g _ _ => g ∈ U) (by simp))
  rw [f.nested_cone.amount_cell f.grid hA, f.nested_span.amount_cell f.grid hA, sub_le_sub_iff_left]
    at e
  exact (f.isRank.eq_of_le (f.nested_cone.mem f.grid hA) (f.nested_span.mem f.grid hA)
    (f.cone_le_span hA) e).symm

end Regular
end Frame
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
