/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.PositiveScore
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Sections
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Coordinates
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HMat
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Decode moment laws in coordinate planes and prove PositiveScore
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

open GridLaw MeasureTheory Gauss
open QMat (unitCol)

variable {k : Kinds}

namespace Plane

variable {c : Bool} (q : Plane k c)

def col : Fin 3 → QCol ℕ := ![unitCol q.i, unitCol q.j, unitCol q.i + unitCol q.j]

theorem active (t) : Active k c (q.col t) := by
  have a {x} (h : k x = c) : Active k c (unitCol x) := by
    rw [← h]
    exact .unitCol _
  fin_cases t
  · exact a q.ki
  · exact a q.kj
  · exact (a q.ki).add (a q.kj)

theorem eval (e : Scale) (A) (t) : probe (q.dec e A) t = e.L⁻¹ * A.quad (q.col t) := by
  fin_cases t <;> simp [probe, dec, read, col, HMat.quad_add]
  simp [QMat.inner_eq_tr, QMat.tr_fintype, QMat.unitRow_mul_apply, QMat.mul_unitCol_apply]
  ring

end Plane

variable {p : Pairs} {pool : Set ℕ}

def layout (hp : p.Valid k pool) : Layout k := fun c => {
  i := p.axis c (cond c 1 0)
  j := p.axis c (cond c 0 1)
  ne := (hp.axis_injective c).ne (by cases c <;> decide)
  ki := hp.kind_axis ..
  kj := hp.kind_axis ..
}

theorem layout_axes (hp : p.Valid k pool) : (layout hp).axes = p.axes 2 := by
  simp [Layout.axes, Plane.axes, layout, Pairs.axes, Pairs.axisSet, Finset.range_add_one,
    Finset.pair_comm]

theorem layout_pair (hp : p.Valid k pool) (i j)
    : (((layout hp false).col i).adj * p.pairing 2 * (layout hp true).col j).tr = cross i j := by
  have z := hp.pairing_apply_axis 2 (show 0 < 2 by decide)
  have t := hp.pairing_apply_axis 2 (show 1 < 2 by decide)
  fin_cases i <;> fin_cases j
    <;> simp [cross, Plane.col, layout, QMat.add_mul, QMat.mul_add, QMat.tr_fintype,
      QMat.mul_unitCol_apply, QMat.unitRow_mul_apply, z, t, (hp.axis_injective true).eq_iff]
  all_goals first | rfl | exact one_add_one_eq_two

def decode (hp : p.Valid k pool) (e : Scale) (A : HMat ℕ) : Duo := fun c => (layout hp c).dec e A

variable (e : Scale)
variable
  {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {g : X → HMat ℕ} {h : Y → HMat ℕ} {β : ℝ} {M : ℕ → ℝ}

open TestBox

theorem bounded (hp : p.Valid k pool) (s : IsShift k p 2 M μ g)
    : Bounded μ (fun x => decode hp e (g x)) (e.L⁻¹ ^ 3 * M 3) where
  fuel_int := by
    refine (s.hasMom.comp (show Pleasant (fun A => fuel (decode hp e A)) from ?_)).integrable
    simp only [fuel, cost3, decode, Plane.dec, Plane.read, Block.smul_a, Block.smul_b,
      Block.smul_x, Block.of_a, Block.of_b, Block.of_x, HMat.diagonal]
    fun_prop
  quad_int := by
    refine (s.hasMom.comp (show Pleasant (fun A => quad (decode hp e A)) from ?_)).integrable
    simp only [quad, Pi.add_apply, Block.add_a, Block.add_b, lin, Block.det, decode, Plane.dec,
      Plane.read, Block.smul_a, Block.smul_b, Block.smul_x, Block.of_a, Block.of_b, Block.of_x,
      HMat.diagonal]
    fun_prop
  fuel_le := by
    have entry (i j : ℕ) : avg μ (fun x => |e.L⁻¹ * (g x i j).re| ^ 3) ≤ e.L⁻¹ ^ 3 * M 3 := by
      have nn := inv_nonneg.mpr e.pos.le
      have eq (x) : |(g x i j).re| = ‖g x i j‖ := by
        obtain ⟨_, e⟩ := mem_qReal.mp ((s.valid x).real_entries i j)
        rw [← e, Quaternion.re_coe, Quaternion.norm_coe, Real.norm_eq_abs]
      simp only [abs_mul, abs_of_nonneg nn, eq, mul_pow, avg_const_mul]
      exact mul_le_mul_of_nonneg_left (s.moment ..) (pow_nonneg nn _)
    have block (c) : avg μ (fun x => cost3 (decode hp e (g x) c)) ≤ 3 * (e.L⁻¹ ^ 3 * M 3) := by
      simp only [cost3, decode, Plane.dec, Plane.read, Block.smul_a, Block.smul_b, Block.smul_x,
        Block.of_a, Block.of_b, Block.of_x, avg_add]
      exact (add_le_add (add_le_add (entry _ _) (entry _ _)) (entry _ _)).trans_eq (by ring)
    rw [show (6 : ℝ) = 3 + 3 by norm_num, add_mul]
    simp only [fuel, avg_add]
    exact add_le_add (block _) (block _)

theorem orth (hp : p.Valid k pool) (c) {n} (i : Fin n → Fin 3)
    : Orth k p 2 (fun _ => c) (fun a => (layout hp c).col (i a)) where
  active _ := Plane.active ..
  eq_zero _ _ f t := by cases f.symm.trans t

theorem prod_probe (hp : p.Valid k pool) (A : HMat ℕ) (b c) (i j)
    : probe (decode hp e A b) i * probe (decode hp e A c) j
      = e.L⁻¹ ^ 2 * (A.quad ((layout hp b).col i) * A.quad ((layout hp c).col j)) := by
  simp only [decode, Plane.eval, sq]
  exact mul_mul_mul_comm ..

theorem moment
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : p.Valid k pool) (law : Law k p 2 β M μ ν g h)
    : delta μ ν (fun x => decode hp e (g x)) (fun y => decode hp e (h y)) quad =
      -(e.L⁻¹ ^ 2 * β / 4096) := by
  apply delta_law
  · intro b i
    have u := law.orth _ _ (orth hp b (fun _ : Fin 1 => i))
    simp only [Fin.prod_univ_one] at u
    simp only [delta, decode, Plane.eval, avg_const_mul, u, sub_self]
  · intro b i j
    have u := law.orth _ _ (orth hp b ![i, j])
    simp [Fin.prod_univ_two] at u
    simp only [delta, prod_probe, avg_const_mul, u, sub_self]
  · intro i j
    simp only [delta, prod_probe, avg_const_mul]
    rw [← mul_sub, law.mixed _ _ (Plane.active ..) (Plane.active ..), layout_pair, mul_assoc]

public theorem positiveScore [Grid.SectionsTheory] : PositiveScore where
  exists_tests {k} {p} {pool} hp {β} hβ M := by
    classical
    obtain ⟨n, hn, price, hprice, ε, he, margin⟩ := choose_scale hβ (M 3)
    let scale : Scale := ⟨n, hn, fun S => natCast_mem S _⟩
    have enc := (layout hp).exists_chart scale
    rw [layout_axes] at enc
    obtain ⟨c, r⟩ := enc
    refine ⟨price, hprice, ε, he, Finset.univ.image c.score, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact c.balanced i
    intro T _ X Y _ _ μ _ ν _ g h law L R cmp cost ic cheap nn P ae
    have test := c.τ_valid
    have val := c.all_valid base
    obtain ⟨a, obsL⟩ := c.sample (decode hp scale) r L law.lane (bounded scale hp law.lane)
      cmp.left (cmp.int_left test val)
    obtain ⟨b, obsR⟩ := c.sample (decode hp scale) r R law.step (bounded scale hp law.step)
      cmp.right (cmp.int_right test val)
    obtain ⟨i, y, hy, le⟩ :=
      positive he hprice margin (moment scale hp law) a b
        (fun x _ hs => c.K_model (cmp.left x) (fun _ j => cmp.full x j) (fun _ _ => trivial) hs)
        (by
          rw [obsL, obsR, avg_const_mul, avg_const_mul]
          exact mul_le_mul_of_nonneg_left (cmp.le test val) c.pos.le)
        ic cheap nn ae
    refine ⟨c.score i, Finset.mem_image_of_mem _ (Finset.mem_univ i), y, hy, ?_⟩
    rw [c.eval]
    exact le

end OAI.NumberTheory.BSD.RADCOM.C05.Four
