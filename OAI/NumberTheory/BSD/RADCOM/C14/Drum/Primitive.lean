/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Equality
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.MaxRank

/-! Drum primitives from restriction family theory. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum

variable {W : Coh} [W.Here]

omit [W.Here] in
private theorem direct_of_span {ι : Type} [Fintype ι] {A : W.C.Ob} {B : ι → W.C.Ob}
    (f : ι → W.C.Arr) (hf : ∀ i, f i :ₒ A ⟶ B i)
    (inj : ∀ U : W.G.Cut, U ≤ (W.η.ob A).full → (∀ i, U ≤ (W.η.arr (f i)).ker) → U = ⊥)
    (sum : ∑ i, W.r (B i) ≤ W.r A) :
    Direct (W.H A) (fun i => (W.Harr (f i).back).im) := by
  apply Direct.of_sup
  · simp_rw [W.Harr_back, W.H_eq]
    apply (Ob.orth_inj (by
      refine Finset.sup_le fun i _ => ?_
      have := hf i; wt) le_rfl).mp
    rw [Ob.orth_full]
    refine inj _ (by wt) fun i => ?_
    rw [← (W.η.arr_on (hf i)).orth_im]
    apply (W.η.ob A).orth_anti
    exact Finset.le_sup (f := fun i => (W.η.arr (f i)).back.im) (Finset.mem_univ i)
  rw [W.rk_H]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) sum
  rw [Arr.len_im, ← W.rk_H, ← (W.Harr_on (hf i).back).src]
  exact Arr.len_le_src _

private theorem ker_sharp {v : W.Place} {A B f lo hi}
    (s : v.Sharp A B f lo hi) {d} (hd : hi ≤ d) :
    W.bmass (v.bredArr d f.back).ker = W.d B - W.d A := by
  have p := s.nonneg.trans (s.le.trans hd)
  rw [← s.loss,
    ← v.defect_eq_loss_of_power p s.on.tgt s.target (s.upper_le hd),
    v.defect_of_eta_epi p s.on.tgt s.target s.generic.epi,
    v.bredArr_back, bmass_orth (A := v.red d B) (by have := s.on; wt),
    (v.redArr_on d s.on).orth_ker]

namespace Good

variable {D : Drum W} (h : D.Good) {X : W.G.Back.Cut}
include h

@[wt] theorem mono_ev {B : Box} {w} (hw : B.mass ≤ w) : (D.ev B w).Mono := by
  rw [ev, bev, W.Harr_back]
  exact (h.rf.maxEval.eval_epi hw).back

@[wt] theorem epi_ev {B : Box} {w} (hw : w ≤ B.mass) : (D.ev B w).Epi := by
  rw [ev, bev, W.Harr_back]
  exact (h.rf.maxEval.eval_mono hw).back

theorem direct_ev {ι : Type} [Fintype ι] {B : ι → Box}
    (hd : Pairwise fun i j => (B i).band.Disj (B j).band) {w} (hw : ∑ i, (B i).mass = w) :
    Direct (W.H (D.T w)) (fun i => (D.ev (B i) w).im) := by
  refine direct_of_span (B := fun i => D.S (B i) w)
    (fun i => D.Y.eval (B i) w) (fun _ => h.rf.valid.eval ..) ?_ ?_
  · intro U a b
    exact le_bot_iff.mp (((h.rf.valid.ker_arr_joint_iff W.η B w U).mpr ⟨a,b⟩).trans_eq
      (h.rf.maxEval.joint_mono hd hw.ge).ker)
  · simp only [h.rank_S, h.rank_T', ← Finset.mul_sum, hw]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) h.pos.le

@[wt] theorem mono_up {A B : Box} (hab : A ≤ B) (w) : (D.up A B w).Mono := by
  rw [up, bup, W.Harr_back]
  exact (h.rf.epi_eta_res hab w).back

theorem direct_up {ι : Type} [Fintype ι] {B : Box} {A : ι → Box} (ha : B.Split A) (w) :
    Direct (W.H (D.S B w)) (fun i => (D.up (A i) B w).im) := by
  refine direct_of_span (B := fun i => D.S (A i) w)
    (fun i => D.Y.res B (A i) w) (fun _ => h.rf.valid.res ..) ?_ ?_
  · intro U a b
    exact le_bot_iff.mp (((h.rf.valid.ker_arr_jointRes_iff W.η B A w U).mpr ⟨a,b⟩).trans_eq
      (h.rf.iso_jointRes ha w).mono.ker)
  · simp [h.rank_S, ← Finset.mul_sum, ha.sum_mass]

theorem del_low {p} (hp : p ∈ D.primes) {w u} (hu : u ≤ w) {d} (hd : 0 ≤ d) {B : Box}
    (low : d ≤ B.lowDepth p (w-u)) :
    (W.place p).bredArr d (D.bdel p B w u) =
      ((W.place p).bred d (D.S B w)).zero ((W.place p).bred d (D.S B u)) := by
  rw [bdel, Place.bredArr_back, (h.rf.sharp _ hp hu).redArr_zero hd low, Ob.back_zero_arr]
  rfl

theorem del_high {p} (hp : p ∈ D.primes) {w u} (hu : u ≤ w) {B : Box} {d}
    (high : B.highDepth p (w-u) ≤ d) :
    W.bmass ((W.place p).bredArr d (D.bdel p B w u)).ker = W.d (D.S B w) - W.d (D.S B u) :=
  ker_sharp (h.rf.sharp _ hp hu) high

theorem mono_cross {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d) {A B} (hab : Box.Cross p d B A) (w) :
    (D.cross p d A B w).Mono :=
  (h.rf.epi_cross hp hd hab w).back

theorem ev_cross {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d) {A B} (hab : Box.Cross p d B A) (w) :
    (W.place p).bredArr d (D.bev B w) ⊚ D.cross p d A B w =
      (W.place p).bredArr d (D.bev A w) := by
  rw [bev, cross, Place.bredArr_back, ← Arr.back_comp,
    (h.rf.isCross hp hd hab).eval, bev, Place.bredArr_back]

@[wt] theorem extend {X} (x : W.Register X) : (D.extend X).Good :=
  ⟨h.rf.right x.neutral, by rw [ρ_extend]; exact mul_pos h.pos x.pos, h.p_mem, h.q_mem, h.ne⟩

theorem cross_extend {X} (x : W.Register X) {p} (hp : p ∈ D.primes) {d} (hd : 0 ≤ d)
    {A B} (hab : Box.Cross p d B A) (w) :
    (D.extend X).cross p d A B w = D.cross p d A B w * ((W.place p).bred d X).id := by
  let v := W.place p
  have e : (D.extend X).cross p d A B w = D.cross p d A B w * X.back.id := by
    simpa only [Arr.back_mul, Ob.back_id] using!
      congrArg Arr.back (h.rf.cross_right x.neutral hp hd hab w)
  rw [← v.bredArr_local hd ((D.extend X).cross_on ..), e, v.bredArr_mul hd,
    v.bredArr_local hd (D.cross_on ..), v.bredArr_id]

@[wt] theorem regular_map_ev {B w} (x : W.Regular (D.S B w) X) :
    W.Regular (D.T w) ((D.ev B w).map X) :=
  x.map (by wt) (h.bev_on ..)

@[wt] theorem regular_comap_ev {w} (x : W.Regular (D.T w) X) (B) :
    W.Regular (D.S B w) ((D.ev B w).comap X) :=
  x.comap (by wt) (h.bev_on ..)

@[wt] theorem regular_map_up {A w} (x : W.Regular (D.S A w) X) (B) :
    W.Regular (D.S B w) ((D.up A B w).map X) :=
  x.map (by wt) (h.bup_on ..)

@[wt] theorem regular_comap_up {B w} (x : W.Regular (D.S B w) X) (A) :
    W.Regular (D.S A w) ((D.up A B w).comap X) :=
  x.comap (by wt) (h.bup_on ..)

@[wt] theorem regular_map_del {B w} (x : W.Regular (D.S B w) X) (p u) :
    W.Regular (D.S B u) ((D.del p B w u).map X) :=
  x.map (by wt) (h.bdel_on ..)

@[wt] theorem regular_comap_del {B u} (x : W.Regular (D.S B u) X) (p w) :
    W.Regular (D.S B w) ((D.del p B w u).comap X) :=
  x.comap (by wt) (h.bdel_on ..)

theorem cost_map_up {A w} (x : W.Regular (D.S A w) X)
    {B} (hab : A ≤ B) :
    W.cost (D.S B w) ((D.up A B w).map X) ≤ W.cost (D.S A w) X := by
  have z := x.cost_map_le (h.bundle_S ..) (h.bup_on A B w)
  rw [← up, (h.mono_up hab w).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact z

theorem cost_nonneg {B : Box} {w} (hw : B.mass ≤ w)
    (x : W.Regular (D.S B w) X) :
    0 ≤ W.cost (D.S B w) X := by
  have z := x.cost_map_le (h.bundle_T _) (h.bev_on ..)
  rw [← ev, (h.mono_ev hw).ker, inf_bot_eq, W.cost_bot, zero_add] at z
  exact le_trans ((h.regular_map_ev x).cost_nonneg (h.neutral _)) z

end Good
end Drum
end OAI.NumberTheory.BSD.RADCOM.C14
