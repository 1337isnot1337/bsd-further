/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Prefix
public import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Project
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Fold
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Basic
import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Flags
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Shingle
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Retention by a finite staircase

Given a decomposition D of the local reduction of L, and for each
summand an input test on A, we form a retention in the reduction
of A⊗L. On each block we join rectangles
(specialization of the test cut of score b+s) ⊛
(block ∩ prefix of duration s), over 0 ≤ s ≤ h.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Folding

open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR C14 C14.Beacon Set

variable {W : Coh} [W.Metric] {ι : Type} [Fintype ι]

structure Recipe (v : W.Place) (b h : ℝ) (A L : W.C.Ob)
    (D : ι → W.C.Back.Cut) (x : ι → Fl W) : Prop
    extends Family W A x where
  n : v.Normal
  pos : 0 < h
  regL : W.Register L
  direct : Direct (v.bred h L) D
  cap (i) : (x i).InCap b (b+h)

section
variable (v : W.Place) (b h : ℝ) (A L : W.C.Ob)
  (D : ι → W.C.Back.Cut) (x : ι → Fl W)

def term (i : ι) (s : ℝ) : W.C.Back.Cut :=
  v.bar h A ((x i).cut s) ⊛ (D i ⊓ v.pfx h L (s-b))

def stair (i : ι) : W.C.Back.Cut :=
  (jumps (x i).cut).sup (term v b h A L D x i)

def retain : W.C.Back.Cut := Finset.univ.sup (stair v b h A L D x)

end

namespace Recipe

-- Operations bundled under the recipe hypothesis for convenient dot notation
set_option linter.unusedSectionVars false

variable {v : W.Place} {b h s : ℝ} {A L : W.C.Ob} {D : ι → W.C.Back.Cut}
  {x : ι → Fl W} (r : Recipe v b h A L D x)
include r

local notation "T" => term v b h A L D x
local notation "S" => stair v b h A L D x
local notation "R" => retain v b h A L D x
local notation "red" => v.bred h
local notation "full" => Ob.full (red (A*L))

private theorem jump_mem (i) (hs : s ∈ jumps (x i).cut) : s ∈ Icc b (b + h) := by
  have f := (r.test i).simple.ladder (r.test i).host
  exact ⟨f.jump_lower ((r.cap i).floor (r.test i).host) hs, f.jump_upper (r.cap i).ceil hs⟩

theorem block (i) : D i ≤ (red L).full := r.direct.le i

theorem cut_host (i) (s) : W.BHost A ((x i).cut s) :=
  ((r.test i).regular s).toBHost

theorem nonneg : 0 ≤ h := r.pos.le

variable [BackAPI]

theorem term_cyl (i) (s) : T i s ≤ (red A).full ⊛ D i :=
  rmul_mono (by wt) inf_le_left

theorem stair_cyl (i) : S i ≤ (red A).full ⊛ D i :=
  Finset.sup_le fun _ _ => r.term_cyl i _

variable [W.Strict] [BackLocal]

theorem cyl_le (i) : (red A).full ⊛ D i ≤ full := by
  rw [v.bred_mul r.nonneg]
  exact rmul_le_full le_rfl (r.block i)

theorem term_le (i) (s) : T i s ≤ full :=
  (r.term_cyl i s).trans (r.cyl_le i)

theorem le : R ≤ full :=
  Finset.sup_le fun i _ => (r.stair_cyl i).trans (r.cyl_le i)

theorem induction {P : W.C.Back.Cut → Prop} (bot : P ⊥)
    (sup : ∀ ⦃u v⦄, u ≤ full → v ≤ full → P u → P v → P (u ⊔ v))
    (one : ∀ i s, s ∈ Icc b (b+h) → P (T i s)) :
    P R := by
  let Q u := u ≤ full ∧ P u
  have q : Q ⊥ := ⟨bot_le,bot⟩
  have f u (a : Q u) v (c : Q v) : Q (u ⊔ v) :=
    ⟨sup_le a.1 c.1, sup a.1 c.1 a.2 c.2⟩
  suffices Q R from this.2
  exact Finset.sup_induction q f (fun i _ => Finset.sup_induction q f
    (fun t ht => ⟨r.term_le i t, one i t (r.jump_mem i ht)⟩))

/-- Extend the increasing prefix cylinder by its endpoint values outside the window. -/
private def prefixCylinder (i : ι) : ℝ → W.C.Back.Cut :=
  IccExtend (le_add_of_nonneg_right r.nonneg : b ≤ b + h) fun t =>
    (red A).full ⊛ (D i ⊓ v.pfx h L (t.val - b))

private theorem stair_meet (i) (hs : s ∈ Icc b (b + h)) (t : ℝ) :
    (v.bar h A ((x i).cut t) ⊛ (red L).full) ⊓ r.prefixCylinder i s =
      v.bar h A ((x i).cut t) ⊛ (D i ⊓ v.pfx h L (s - b)) := by
  rw [prefixCylinder, IccExtend_of_mem _ _ hs]
  exact exchange_rmul (v.bar_le ..) (inf_le_left.trans (r.block i))

/-- The two cylinders run in opposite directions. The jumps of the test flag
give a grid for the decreasing cylinder, and all lie in the prefix window. -/
private theorem stair_shingle (i) :
    Ridge.Shingle (jumps (x i).cut) ((red A).full ⊛ (red L).full)
      (fun t => v.bar h A ((x i).cut t) ⊛ (red L).full) (r.prefixCylinder i) (S i) := by
  have f := (r.test i).simple.ladder (r.test i).host
  let k := fun U => v.bar h A U ⊛ (red L).full
  have ladder : Ladder ((red A).full ⊛ (red L).full) (fun t => k ((x i).cut t)) := by
    refine f.map k (fun _ _ l u =>
      rmul_mono (r.n.toExtended.bar_mono r.nonneg ⟨r.reg.bundle, u⟩ l) le_rfl) ?_ ?_
    · simp only [k, v.bar_full r.nonneg r.reg.bundle]
    · simp [k, v.bar_bot r.nonneg r.reg.bundle]
  have mono : Monotone (r.prefixCylinder i) := by
    unfold prefixCylinder
    apply Monotone.IccExtend
    intro s t le
    have dur : s.val - b ≤ t.val - b := sub_le_sub_right (show s.val ≤ t.val from le) b
    have hi : t.val - b ≤ h := by linarith only [t.property.2]
    exact rmul_mono le_rfl (inf_le_inf le_rfl
      (v.pfx_mono (sub_nonneg.mpr s.property.1) dur hi L))
  have eq : S i = (jumps (x i).cut).sup (fun t => k ((x i).cut t) ⊓ r.prefixCylinder i t) :=
    Finset.sup_congr rfl fun t ht => (r.stair_meet i (r.jump_mem i ht) t).symm
  rw [eq]
  exact Ridge.Shingle.build ladder (f.step.grid.map k) mono

theorem le_retain (i) (hs : s ∈ Icc b (b+h)) : T i s ≤ R := by
  have le := (r.stair_shingle i).lower s
  rw [r.stair_meet i hs] at le
  exact le.trans (Finset.le_sup (f := S) (Finset.mem_univ i))

theorem term_mass (i) (hs : s ∈ Icc b (b+h)) (t) :
    W.bmass (v.bar h A ((x i).cut t) ⊛ (D i ⊓ v.pfx h L (s-b))) =
      len ((x i).cut t) * ((s-b) * (W.bmass (D i) / h)) := by
  rw [r.n.toExtended.bmass_bar_rmul r.nonneg (r.cut_host i t) r.regL.bundle
    (inf_le_left.trans (r.block i))]
  congr 1
  rw [← mul_div_assoc, eq_div_iff (ne_of_gt r.pos), mul_comm _ h]
  exact v.bmass_inf_pfx_direct (sub_nonneg.mpr hs.1)
    (by linarith only [hs.2]) r.regL.bundle r.direct i

/-- At each jump the loss of cut length is weighted by the prefix duration
and the mass per unit duration of the block. -/
theorem stair_mass (i) :
    W.bmass (S i) =
      W.r A * ((x i).mean - b) * (W.bmass (D i) / h) := by
  have f := (r.test i).simple.ladder (r.test i).host
  have shifted : ∑ t ∈ jumps (x i).cut,
      (t - b) * (len ((x i).cut t) - len (after (x i).cut t)) = W.r A * ((x i).mean - b) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← f.pay_jumps len, f.telescope len,
      (r.test i).simple.pay_len (r.test i).host, Cut.len_bot, Ob.len_full, W.rk_H]
    ring
  rw [(r.stair_shingle i).charge, ← shifted, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hw := r.jump_mem i ht
  obtain ⟨u, _, hu⟩ := f.step.exists_after t
  rw [f.step.after_map (fun U => v.bar h A U ⊛ (red L).full), ← hu,
    r.stair_meet i hw, r.stair_meet i hw, r.term_mass i hw, r.term_mass i hw]
  ring

theorem stair_indep : Finset.univ.SupIndep S := by
  have d : Finset.univ.SupIndep (fun i => (red A).full ⊛ D i) := by
    apply r.direct.indep.map_below ((red A).full ⊛ ·) r.direct.sup_eq.le
      (rmul_bot _) _ (fun _ _ => rmul_inf le_rfl)
    rw [← v.bar_full r.nonneg r.reg.bundle]
    exact fun _ _ => r.n.toExtended.bar_rmul_sup r.nonneg ⟨r.reg.bundle, le_rfl⟩ r.regL.bundle
  exact d.mono (fun i _ => r.stair_cyl i)

theorem sum_weights :
    ∑ i, W.bmass (D i) / h = W.r L := by
  rw [← Finset.sum_div, ← r.direct.indep.charge_sup, r.direct.sup_eq,
    r.n.bmass_bred r.nonneg r.regL.bundle, mul_div_cancel_left₀ _ r.pos.ne']

theorem weight_nn (i) : 0 ≤ W.bmass (D i) / h :=
  div_nonneg ((v.strict_bred r.nonneg L).nonneg (r.block i)) r.nonneg

theorem mass :
    W.bmass R =
      W.r A * ((∑ i, (x i).mean * (W.bmass (D i) / h)) - b * W.r L) := by
  rw [retain, r.stair_indep.charge_sup, ← r.sum_weights, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [r.stair_mass, ← sub_mul, mul_assoc]

variable [W.TensorCompat]

theorem target : Target v h (A*L) R :=
  ⟨r.n, r.nonneg, r.reg.mul r.regL, r.le⟩

theorem mean :
    (project v b h (A*L) R).mean * W.r L =
      ∑ i, (x i).mean * (W.bmass (D i) / h) := by
  have e := r.target.mean (b:=b)
  rw [r.mass, r_mul] at e
  apply mul_left_cancel₀ r.reg.pos.ne'
  linear_combination e

theorem mean_le {a : ℝ} (m : ∀ i, (x i).mean ≤ a) :
    (project v b h (A*L) R).mean ≤ a := by
  rw [← mul_le_mul_iff_left₀ r.regL.pos, r.mean, ← r.sum_weights, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (m i) (r.weight_nn i)

end Recipe

end OAI.NumberTheory.BSD.RADCOM.Coh.Folding
