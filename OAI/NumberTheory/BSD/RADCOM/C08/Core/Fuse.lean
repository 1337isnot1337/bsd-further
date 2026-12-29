/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C08.Core.PinPair
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

set_option maxHeartbeats 60000
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rotor.FusionProof
open Sheet Kernel Atlas Filter Topology Set

variable {G : QGroup}

lemma by_countable (D : Profile G) (p : Profile G → Prop)
    (hz : p 0) (hs : ∀ X Y, p X → p Y → p (X ⊔ Y))
    (hc : IsClosed {X | p X})
    (S : Set (Profile G)) (hS : S.Countable)
    (h : ∀ (z : Z G) (x : ℝ), 0 ≤ x → x < D z →
      ∃ X ∈ S, p X ∧ X ≤ D ∧ x < X z) :
    p D := by
  let T := {X ∈ insert 0 S | p X ∧ X ≤ D}
  obtain ⟨f, e⟩ := ((hS.insert 0).mono (show T ⊆ insert 0 S from fun _ h => h.1)).exists_eq_range
    ⟨0, mem_insert _ _, hz, bot_le⟩
  have hf n : f n ∈ T := e ▸ mem_range_self n
  let s n := (Finset.range n).sup f
  have ps n : p (s n) := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      dsimp only [s]
      rw [Finset.range_add_one, Finset.sup_insert]
      exact hs _ _ (hf n).2.1 ih
  have hle n : s n ≤ D := Finset.sup_le fun _ _ => (hf _).2.2
  suffices t : Tendsto s atTop (𝓝 D) from hc.mem_of_tendsto t (.of_forall ps)
  apply D.tendsto_of_dominated D hle
  intro z
  refine tendsto_order.mpr ⟨?_, fun _ hx => .of_forall fun n => (hle n z).trans_lt hx⟩
  intro x hx
  rcases lt_or_ge x 0 with h0|h0
  · exact .of_forall fun n => h0.trans_le ((s n).nonneg z)
  obtain ⟨X, hm, hp, hl, hz⟩ := h z x h0 hx
  obtain ⟨i, rfl⟩ : X ∈ range f := e ▸ (show X ∈ T from ⟨mem_insert_of_mem _ hm, hp, hl⟩)
  filter_upwards [eventually_gt_atTop i] with n hn
  exact hz.trans_le ((show f i ≤ s n from Finset.le_sup (Finset.mem_range.mpr hn)) z)

lemma rat_split (s : ℚ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ (s : ℝ)) (hlt : (s : ℝ) < p + q) :
    ∃ a t : ℚ, (a : ℝ) ∈ Icc 0 p ∧ (t : ℝ) ∈ Icc 0 q ∧ (a : ℝ) + t = s := by
  rcases le_or_gt (s : ℝ) p with h|h
  · exact ⟨s, 0, ⟨hs,h⟩, by simpa, by simp⟩
  rcases le_or_gt (s : ℝ) q with k|k
  · exact ⟨0, s, by simpa, ⟨hs,k⟩, by simp⟩
  obtain ⟨a, h1, h2⟩ := exists_rat_btwn (sub_lt_iff_lt_add.mpr hlt)
  refine ⟨a, s-a, ⟨(sub_nonneg.mpr k.le).trans h1.le, h2.le⟩, ?_, by simp⟩
  rw [Rat.cast_sub]
  exact ⟨sub_nonneg.mpr (h2.trans h).le, sub_le_comm.mp h1.le⟩

lemma rat_band (z s r L b η : ℝ) (hη : 0 < η)
    (h1 : r + b / Real.exp z < s) (h2 : s < L / Real.exp z) :
    ∃ l u : ℚ, z ∈ Ioo (l : ℝ) u ∧ (u : ℝ) - l < η ∧
      Real.exp u * s ≤ L ∧ r + b / Real.exp l ≤ s := by
  have c (x : ℝ) : Continuous fun y => x / Real.exp y :=
    continuous_const.div Real.continuous_exp fun _ => (Real.exp_pos _).ne'
  -- Both inequalities persist throughout one interval of width at most η.
  have band : ∀ᶠ y in 𝓝 z, r + b / Real.exp y < s ∧ s < L / Real.exp y ∧
      y ∈ Ioo (z - η / 2) (z + η / 2) :=
    ((continuous_const.add (c b)).continuousAt.eventually (gt_mem_nhds h1)).and
      (((c L).continuousAt.eventually (lt_mem_nhds h2)).and
        (Ioo_mem_nhds (sub_lt_self _ (half_pos hη)) (lt_add_of_pos_right _ (half_pos hη))))
  obtain ⟨_, _, ⟨ha, hb⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp band
  obtain ⟨l, ha', hl⟩ := exists_rat_btwn ha
  obtain ⟨u, hu, hb'⟩ := exists_rat_btwn hb
  obtain ⟨lower, _, left, _⟩ := sub ⟨ha', hl.trans hb⟩
  obtain ⟨_, upper, _, right⟩ := sub ⟨ha.trans hu, hb'⟩
  exact ⟨l, u, ⟨hl, hu⟩, (sub_lt_sub right left).trans_eq (by ring),
    by rw [mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).mp upper.le, lower.le⟩

def cell (P Q D : Profile G) (l u a t r : ℝ) : Set (Z G) :=
  {z | z.t ∈ Ioo l u ∧ a ≤ P z ∧ t ≤ Q z ∧ r ≤ D z}

lemma cell_meas (P Q D : Profile G) (l u a t r : ℝ) :
    MeasurableSet (cell P Q D l u a t r) :=
  (measurableSet_Ioo.preimage Z.continuous_t.measurable).inter <|
    (measurableSet_le measurable_const P.measurable).inter <|
      (measurableSet_le measurable_const Q.measurable).inter
        (measurableSet_le measurable_const D.measurable)

variable {W : Coh} {T : Kernel W G} {R : Rotor W G} [R.Atlas] [R.Audit]

/-- Interpolate on small rational cells and close under finite joins and limits. -/
public theorem _root_.OAI.NumberTheory.BSD.RADCOM.Kernel.Input.fusion
    (h : T.Input R) (g : R.rotation.Germ)
    (P Q D : Profile G) (L b : ℝ)
    (hb : 0 < b) (hl : b ≤ L) (hd : ∀ z, 0 < D z → D z + b / z.R ≤ min (P z + Q z) (L / z.R))
    : shorter b (T.high g L P ⊓ T.low g L Q) ≤ T.high g b D ⊓ T.low g b D := by
  let steps : ℚ × ℚ × ℚ × ℚ × ℚ → Profile G := fun (l, u, a, t, r) =>
    Profile.step (cell P Q D l u a t r) r
  refine by_countable D
    (fun X => shorter b (T.high g L P ⊓ T.low g L Q) ≤ T.high g b X ⊓ T.low g b X)
    ?_ ?_ ?_ (range steps) (countable_range _) ?_
  · rw [h.high_zero g hb, h.low_zero g hb, inf_idem]
    exact le_top
  · intro X Y hX hY
    rw [h.high_sup g hb, h.low_sup g hb, inf_inf_inf_comm]
    exact le_inf hX hY
  · exact isClosed_le continuous_const ((h.continuous_high g hb).inf (h.continuous_low g hb))
  intro z x hx hxz
  let M := max (D z) (max (P z) (Q z))
  have hD : 0 < D z := hx.trans_lt hxz
  have dm : D z ≤ M := le_max_left ..
  obtain ⟨η, hη, interp⟩ := h.interpolation g M (hD.trans_le dm)
  obtain ⟨r, xr, rd⟩ := exists_rat_btwn hxz
  have rp := hx.trans_lt xr
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn ((add_lt_add_left rd (b / z.R)).trans_le (hd z hD))
  have sp := (add_pos rp (div_pos hb z.R_pos)).trans h1
  obtain ⟨a, t, ha, ht, heq⟩ := rat_split s _ _ (P.nonneg z) (Q.nonneg z) sp.le (lt_min_iff.mp h2).1
  obtain ⟨l, u, hz, width, upper, lower⟩ := rat_band z.t s r L b η hη h1 (lt_min_iff.mp h2).2
  let V := cell P Q D l u a t r
  have hzV : z ∈ V := ⟨hz, ha.2, ht.2, rd.le⟩
  have hm : MeasurableSet V := cell_meas ..
  have hbdd : Bornology.IsBounded V :=
    D.isBounded_support.subset fun _ hv => D.mem_support.mpr (rp.trans_le hv.2.2.2)
  refine ⟨Profile.step V r, ⟨(l, u, a, t, r), rfl⟩, ?_, D.step_le (fun _ hv => hv.2.2.2), ?_⟩
  swap
  · rwa [Profile.step_apply_of_mem hm hbdd rp.le hzV]
  have pm : P z ≤ M := le_sup_of_le_right le_sup_left
  have qm : Q z ≤ M := le_sup_of_le_right le_sup_right
  have e :=
    interp _ _ (hz.1.trans hz.2) width V hm
      (fun _ hv => hv.1)
      a t r L b ⟨ha.1, ha.2.trans pm⟩ ⟨ht.1, ht.2.trans qm⟩ ⟨rp.le, rd.le.trans dm⟩ hb hl
      (by rwa [heq]) (by rwa [heq])
  refine le_trans (shorter_mono g hb hl h.neutral.bundle ?_) ((h.fusion_iff g hb hl).mp e)
  exact inf_le_inf (h.high_anti g (hb.trans_le hl) (P.step_le fun _ hv => hv.2.1))
    (h.low_anti g (hb.trans_le hl) (Q.step_le fun _ hv => hv.2.2.1))

end OAI.NumberTheory.BSD.RADCOM.Rotor.FusionProof

public section
namespace OAI.NumberTheory.BSD.RADCOM.Kernel.Input
open Rotor Rotor.Atlas

variable {W : Coh} {G : QGroup} {T : Kernel W G} {R : Rotor W G} [R.Atlas] [R.Audit]
variable (h : T.Input R) (g : R.rotation.Germ) {b : ℝ} (hb : 0 < b)
include h hb

/-- Pin of any sequence common to both input kernels lies under both target
pins. Apply fusion from sufficiently long duration. -/
lemma fuse_seq {P Q D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z + Q z)
    {x} (hx : W.VisibleSeq T.obj x)
    (hp : x ≤ fun _ => T.ker P) (hq : x ≤ T.sweep g Q) :
    pin g b T.obj x ≤ T.high g b D ⊓ T.low g b D := by
  let L := D.rev.height + b
  have hL : b ≤ L := le_add_of_nonneg_left D.rev.height_nonneg
  have pL := hb.trans_le hL
  rw [← shorter_pin g hb hL hx]
  have hle : pin g L T.obj x ≤ T.high g L P ⊓ T.low g L Q :=
    le_inf (pin_mono g pL hx (h.visible _).seq hp)
      (pin_mono g pL hx (h.visible_sweep g Q) hq)
  refine (shorter_mono g hb hL h.neutral.bundle hle).trans ?_
  apply h.fusion g _ _ _ L b hb hL
  intro z hz
  refine le_min (hd z hz) ((le_div_iff₀ z.R_pos).mpr ?_)
  rw [add_mul, div_mul_cancel₀ _ z.R_pos.ne', mul_comm, ← Profile.rev_inv]
  exact add_le_add_left (D.rev.le_height _) _

lemma high_le_low {P D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z) :
    T.high g b P ≤ T.low g b D := by
  have hd' : ∀ z, 0 < D z → D z + b / z.R ≤ P z + (0 : Profile G) z := by simpa
  refine (h.fuse_seq g hb hd' (h.visible _).seq le_rfl ?_).trans inf_le_right
  intro n
  rw [sweep, Profile.rt_zero, h.ker_zero]
  exact (h.visible _).le

lemma low_le_high {P D : Profile G}
    (hd : ∀ z, 0 < D z → D z + b / z.R ≤ P z) :
    T.low g b P ≤ T.high g b D := by
  have hd' : ∀ z, 0 < D z → D z + b / z.R ≤ (0 : Profile G) z + P z := by simpa
  refine (h.fuse_seq g hb hd' (h.visible_sweep g _) ?_ le_rfl).trans inf_le_left
  rw [h.ker_zero]
  exact (h.visible_sweep g _).le

end OAI.NumberTheory.BSD.RADCOM.Kernel.Input
