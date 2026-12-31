/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Match
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Fair
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Desk

open MeasureTheory Filter Set
open scoped Topology

/-! ## Analysis: exponential tails, translating -/

public structure Tail (K : ℝ) (F : ℝ → ℝ) : Prop where
  nonneg (t) : 0 ≤ F t
  anti : Antitone F
  le {t} (ht : 0 ≤ t) : F t ≤ 3 * K * Real.exp (-t / 2)

namespace Tail

variable {K : ℝ} {F : ℝ → ℝ}

private lemma exp_int (K : ℝ) :
    IntegrableOn (fun t => 3*K * Real.exp (-t/2)) (Ioi 0) := by
  simp_rw [show ∀ t : ℝ, -t/2 = (-(1/2)) * t from fun t => by ring]
  exact (integrableOn_exp_mul_Ioi (by norm_num) _).integrable.const_mul _

private lemma bound (h : Tail K F) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖F t‖ ≤ 3*K * Real.exp (-t/2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (h.nonneg t)]
  exact h.le (mem_Ioi.mp ht).le

public lemma int (h : Tail K F) : IntegrableOn F (Ioi 0) :=
  (exp_int _).integrable.mono' h.anti.measurable.aestronglyMeasurable h.bound

public lemma integral_le (h : Tail K F) : (∫ t in Ioi 0, F t) ≤ 6*K := by
  refine (setIntegral_mono_on h.int (exp_int K) measurableSet_Ioi
    (fun _ ht => h.le (mem_Ioi.mp ht).le)).trans_eq ?_
  simp_rw [show ∀ t : ℝ, -t/2 = (-(1/2)) * t from fun t => by ring]
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num), mul_zero, Real.exp_zero]
  ring

public lemma limit {f : ℝ → ℝ → ℝ} (h : ∀ᶠ J in atTop, Tail K (f J))
    (lim : ∀ t, Tendsto (fun J => f J t) atTop (𝓝 (F t))) :
    Tail K F ∧ Tendsto (fun J => ∫ t in Ioi 0, f J t) atTop (𝓝 (∫ t in Ioi 0, F t)) :=
  ⟨⟨fun t => ge_of_tendsto (lim t) (h.mono fun _ hf => hf.nonneg t),
    fun _ _ ht => le_of_tendsto_of_tendsto (lim _) (lim _) (h.mono fun _ hf => hf.anti ht),
    fun ht => le_of_tendsto (lim _) (h.mono fun _ hf => hf.le ht)⟩,
   tendsto_integral_filter_of_dominated_convergence _
    (h.mono fun _ hf => hf.int.integrable.aestronglyMeasurable)
    (h.mono fun _ hf => hf.bound)
    (exp_int K) (Eventually.of_forall lim)⟩

private lemma slice (h : Tail K F) {H : ℝ} (hH : 0 ≤ H) :
    H * F H ≤ ∫ t in Ioc 0 H, F t := by
  have small := h.int.mono_set (Ioc_subset_Ioi_self : Ioc 0 H ⊆ Ioi 0)
  have aux : IntegrableOn (fun _ => F H) (Ioc 0 H) :=
    integrableOn_const (by simp)
  have bound := setIntegral_mono_on aux small measurableSet_Ioc (fun t ht => h.anti ht.2)
  rwa [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hH, smul_eq_mul] at bound

private lemma slice_le {G : ℝ → ℝ} {H d : ℝ} (h : Tail K F) (hg : IntegrableOn G (Ioi 0))
    (hH : 0 ≤ H)
    (move : ∀ t, 0 ≤ t → F t - F (t+H) ≤ d * G t) :
    H * F 0 ≤ d * ((∫ t in Ioi 0, G t) + H * G 0) := by
  have h' : Tail K (fun t => F (t+H)) :=
    ⟨fun _ => h.nonneg _, fun _ _ ht => h.anti (add_le_add ht le_rfl),
      fun ht => (h.anti (le_add_of_nonneg_right hH)).trans (h.le ht)⟩
  have tr := (measurePreserving_add_right volume H).setIntegral_preimage_emb
    (Homeomorph.addRight H).measurableEmbedding F (Ioi H)
  rw [preimage_add_const_Ioi, sub_self] at tr
  have bound : H * F H ≤ d * ∫ t in Ioi 0, G t := by
    refine (h.slice hH).trans ?_
    rw [← Ioi_sdiff_Ioi, setIntegral_sdiff measurableSet_Ioi h.int (Ioi_subset_Ioi hH),
      ← tr, ← integral_sub h.int h'.int, ← integral_const_mul]
    exact setIntegral_mono_on (h.int.integrable.sub h'.int) (hg.integrable.const_mul d)
      measurableSet_Ioi (fun t ht => move t (mem_Ioi.mp ht).le)
  have at0 := move 0 le_rfl
  rw [zero_add] at at0
  linear_combination bound + mul_le_mul_of_nonneg_left at0 hH

/-- A step of length `u * J` costs at most `u * G t`. After integration,
only the endpoint correction `u * J * G 0` remains to be sent to zero. -/
private lemma slice_limit {G : ℝ → ℝ} (h : Tail K F) (hg : IntegrableOn G (Ioi 0))
    {J : ℝ} (hJ : 0 < J)
    (move : ∀ t u, 0 ≤ t → 0 ≤ u → F t - F (t + u * J) ≤ u * G t) :
    J * F 0 ≤ ∫ t in Ioi 0, G t := by
  let I := ∫ t in Ioi 0, G t
  have bound : Tendsto (fun u => I + u * J * G 0) (𝓝[>] 0) (𝓝 I) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (a := (0 : ℝ))
      (((tendsto_id.mul_const J).mul_const (G 0)).const_add I)
  apply ge_of_tendsto bound
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  apply le_of_mul_le_mul_left _ hu
  rw [← mul_assoc u J]
  exact h.slice_le hg (mul_nonneg hu.le hJ.le) (fun t ht => move t u ht hu.le)

end Tail

/-! ## Path gains and rectangular differences -/

variable {X Y : Plate} {D : Desk X Y} [D.Laws]
variable {x a : X} {y b : Y} {K J : ℝ}

/-- First-order path gain. -/
@[expose]
public def gain (D : Desk X Y) (x a : X) (y : Y) (J s : ℝ) : ℝ := D.T (X.path x a s) y J - D.T x y J

private lemma gain_nonneg (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) (s) : 0 ≤ D.gain x a y J s :=
  sub_nonneg.mpr ((hx.path ha s).T_mono hy hJ (X.le_path ..) le_rfl)

private lemma gain_anti (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) : Antitone (D.gain x a y J) :=
  fun _ _ h => sub_le_sub ((hx.path ha _).T_mono hy hJ (X.path_anti x a h) le_rfl) le_rfl

public lemma Control.gain (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    Tail K (D.gain x a y J) :=
  ⟨gain_nonneg hx.fair ha.fair hy.fair (zero_lt_two.trans_le hJ),
    gain_anti hx.fair ha.fair hy.fair (zero_lt_two.trans_le hJ),
    fun ht => hx.path_bound ha hy ht hJ⟩

private lemma gain_mono (hx : D.Fair x) (ha : D.Fair a) (hb : D.rev.Fair b)
    (hJ : 0 < J) (hy : y ≤ b) (s) :
    D.gain x a y J s ≤ D.gain x a b J s := by
  unfold gain T
  linear_combination mul_le_mul_of_nonneg_left
    ((hx.path ha s).cross hb hJ (X.le_path ..) hy) hJ.le

private lemma gain_lift (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x a y s H) :
    D.gain x a (Y.lift y H) J s = Real.exp (H/J) * D.gain x a y J s := by
  unfold gain T
  rw [D.R_lift_right hJ, D.R_lift_right hJ]
  ring

private def wedge (D : Desk X Y) (x a : X) (y b : Y) (J s t : ℝ) : ℝ :=
  D.gain x a (Y.path y b t) J s - D.gain x a y J s

private lemma wedge_rev (D : Desk X Y) (x a : X) (y b : Y) (J s t : ℝ) :
    D.wedge x a y b J s t = D.rev.wedge y b x a J t s := by
  unfold wedge gain
  simp only [rev_T]
  ring

private lemma wedge_anti (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hb : D.rev.Fair b) (hJ : 0 < J) (s) :
    Antitone (D.wedge x a y b J s) :=
  fun _ _ ht => sub_le_sub
    (gain_mono hx ha (hy.path hb _) hJ (Y.path_anti y b ht) s) le_rfl

public lemma Control.wide (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    Tail (K+K) (D.gain x a (y ⊔ b) J) :=
  have h := le_add_of_nonneg_right (a := K) hx.pos.le
  (hx.mono h).gain (ha.mono h) (hy.sup hb) hJ

private lemma wedge_tail (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    Tail (K+K) (fun t => D.wedge x a y b J t t) := by
  have jp := zero_lt_two.trans_le hJ
  have anti := wedge_anti hx.fair ha.fair hy.fair hb.fair jp
  refine ⟨fun t => sub_nonneg.mpr (gain_mono hx.fair ha.fair (hy.fair.path hb.fair t)
    jp (Y.le_path ..) t), ?_, ?_⟩
  · intro t u h
    dsimp only
    refine (anti u h).trans ?_
    rw [wedge_rev D, wedge_rev D]
    exact wedge_anti hy.fair hb.fair hx.fair ha.fair jp t h
  · intro t ht
    refine (anti t ht).trans ?_
    rw [wedge, Y.path_zero]
    exact (sub_le_self _ (gain_nonneg hx.fair ha.fair hy.fair jp t)).trans
      ((hx.wide ha hy hb hJ).le ht)

/-- Shifting the second path by `u * J` retains at least `exp (-u)` of the
initial gain. The tangent at zero bounds the loss by `u` times that gain. -/
private lemma wedge_step (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hb : D.rev.Fair b) (hJ : 0 < J) {t s u : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ s) (hu : 0 ≤ u) :
    D.wedge x a y b J s t - D.wedge x a y b J s (t + u * J) ≤
      u * D.gain x a (y ⊔ b) J t := by
  have retained := gain_mono hx ha ((hy.path hb _).lift _)
    hJ (Y.path_shift y b t (mul_nonneg hu hJ.le)) s
  rw [gain_lift D hJ, mul_div_cancel_right₀ _ hJ.ne',
    ← inv_mul_le_iff₀ (Real.exp_pos u), ← Real.exp_neg] at retained
  have tangent := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u))
    (gain_nonneg hx ha (hy.path hb t) hJ s)
  calc
    _ ≤ u * D.gain x a (Y.path y b t) J s := by
      unfold wedge
      linear_combination tangent.trans retained
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hu
      rw [← Y.path_zero]
      exact (gain_anti hx ha (hy.path hb _) hJ hs).trans
        (gain_mono hx ha (hy.path hb 0) hJ (Y.path_anti _ _ ht) t)

@[expose]
public def area (D : Desk X Y) (x a : X) (y : Y) (J : ℝ) : ℝ := ∫ t in Ioi 0, D.gain x a y J t

private lemma wedge_bound (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    J * D.wedge x a y b J 0 0 ≤
      D.area x a (y ⊔ b) J + D.rev.area y b (x ⊔ a) J := by
  have l := (hx.wide ha hy hb hJ).int.integrable
  have r := (hy.wide hb hx ha hJ).int.integrable
  have jp := zero_lt_two.trans_le hJ
  rw [area, area, ← integral_add l r]
  refine (wedge_tail hx ha hy hb hJ).slice_limit (l.add r) jp ?_
  intro t u ht hu
  have m := wedge_step hx.fair ha.fair hy.fair hb.fair jp ht le_rfl hu
  have n := wedge_step hy.fair hb.fair hx.fair ha.fair jp ht
    (le_add_of_nonneg_right (mul_nonneg hu jp.le)) hu
  rw [← wedge_rev D, ← wedge_rev D] at n
  dsimp only [Pi.add_apply]
  linear_combination m + n

/-- Mixed difference at second scale. -/
@[expose]
public def rect (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) : ℝ :=
  D.err x y J + D.err a b J - D.err a y J - D.err x b J

public lemma rect_T (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) :
    D.rect x a y b J = J * (D.T x y J + D.T a b J - D.T a y J - D.T x b J) := by
  unfold rect err
  ring

private lemma rect_split (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) :
    D.rect x a y b J = J * (D.wedge x a y b J 0 0 + D.wedge a x b y J 0 0 -
      D.wedge a x y b J 0 0 - D.wedge x a b y J 0 0) := by
  rw [rect_T]
  congr 1
  simp only [wedge, gain, Plate.path_zero, sup_comm a x, sup_comm b y]
  ring

@[expose]
public def size (D : Desk X Y) (x a : X) (y : Y) (J : ℝ) : ℝ := D.area x a y J + D.area a x y J

public lemma Control.rect_le_size (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.rect x a y b J ≤ D.size x a (y ⊔ b) J + D.rev.size y b (x ⊔ a) J := by
  rw [rect_split]
  calc
    _ ≤ J * (D.wedge x a y b J 0 0 + D.wedge a x b y J 0 0) :=
      mul_le_mul_of_nonneg_left
        ((sub_le_self _ ((wedge_tail hx ha hb hy hJ).nonneg 0)).trans
          (sub_le_self _ ((wedge_tail ha hx hy hb hJ).nonneg 0)))
        (zero_le_two.trans hJ)
    _ ≤ _ := by
      rw [mul_add]
      refine (add_le_add (wedge_bound hx ha hy hb hJ)
        (wedge_bound ha hx hb hy hJ)).trans_eq ?_
      rw [sup_comm a x, sup_comm b y, size, size]
      exact add_add_add_comm ..

private lemma Control.size_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.size x a (y ⊔ b) J ≤ 24*K :=
  (add_le_add (hx.wide ha hy hb hJ).integral_le
    (ha.wide hx hy hb hJ).integral_le).trans_eq (by ring)

public lemma Control.rect_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.rect x a y b J ≤ 48*K :=
  (hx.rect_le_size ha hy hb hJ).trans <|
    (add_le_add (hx.size_le ha hy hb hJ)
      (hy.size_le hb hx ha hJ)).trans_eq (by ring)

public lemma Control.abs_rect_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    |D.rect x a y b J| ≤ 48*K := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_, hx.rect_le ha hy hb hJ⟩
  rw [show -D.rect x a y b J = D.rect a x y b J by unfold rect; ring]
  exact ha.rect_le hx hy hb hJ

/-! ## Limits -/

public lemma Good.T_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.T x y) atTop (𝓝 (D.v x + D.rev.v y)) := by
  obtain ⟨k,hxk,hyk⟩ := (hx.control.and hy.control).exists
  have lim : Tendsto (fun J => D.rect x X.o y Y.o J / J) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
      _ (tendsto_const_nhds (x := 48*k) |>.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 2] with J hJ
    have jp := zero_lt_two.trans_le hJ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos jp]
    exact div_le_div_of_nonneg_right
      (hxk.abs_rect_le (D.control_o hxk.one) hyk (D.rev.control_o hxk.one) hJ) jp.le
  have lim' := lim.add (hx.T_v.add hy.T_v)
  rw [zero_add] at lim'
  refine lim'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [rect_T, mul_div_cancel_left₀ _ hJ.ne', rev_T, D.align_o.T_eq hJ]
  ring

public lemma Good.q_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.q x y) atTop (𝓝 (D.v x + D.rev.v y)) :=
  hx.q_of_lim hy (hx.T_lim hy)

private lemma Good.gain_lim (hx : D.Good x) (ha : D.Good a) (hy : D.rev.Good y) (t) :
    Tendsto (fun J => D.gain x a y J t) atTop (𝓝 (D.rawCall x a t)) := by
  have h := ((hx.path ha t).T_lim hy).sub (hx.T_lim hy)
  rw [add_sub_add_right_eq_sub] at h
  exact h

public lemma Control.tail (hx : D.Control K x) (ha : D.Control K a) :
    Tail K (D.rawCall x a) :=
  (Tail.limit ((eventually_ge_atTop 2).mono (fun _ h =>
      hx.gain ha (D.rev.control_o hx.one) h))
    (hx.good.gain_lim ha.good D.rev.good_o)).1

public lemma Good.rawCall_int (hx : D.Good x) (ha : D.Good a) :
    IntegrableOn (D.rawCall x a) (Ioi 0) := by
  obtain ⟨_,h,k⟩ := (hx.control.and ha.control).exists
  exact (h.tail k).int

private lemma Control.area_lim (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) :
    Tendsto (D.area x a y) atTop (𝓝 (∫ t in Ioi 0, D.rawCall x a t)) :=
  (Tail.limit ((eventually_ge_atTop 2).mono (fun _ h => hx.gain ha hy h))
    (hx.good.gain_lim ha.good hy.good)).2

public lemma Good.size_lim (hx : D.Good x) (ha : D.Good a) (hy : D.rev.Good y) :
    Tendsto (D.size x a y) atTop (𝓝 (D.rawHalf x a)) := by
  rw [rawHalf, integral_add (hx.rawCall_int ha) (ha.rawCall_int hx)]
  obtain ⟨_,p,q,r⟩ := (hx.control.and (ha.control.and hy.control)).exists
  exact (p.area_lim q r).add (q.area_lim p r)

/-- The sum of the two path sizes bounds the rectangle for all sufficiently
large separations and tends to the sum of the two initial half squared distances. -/
public lemma Good.rect_majorant (hx : D.Good x) (ha : D.Good a)
    (hy : D.rev.Good y) (hb : D.rev.Good b) :
    ∃ f : ℝ → ℝ, Tendsto f atTop (𝓝 (D.rawHalf x a + D.rev.rawHalf y b)) ∧
      D.rect x a y b ≤ᶠ[atTop] f := by
  refine ⟨fun J => D.size x a (y ⊔ b) J + D.rev.size y b (x ⊔ a) J,
    (hx.size_lim ha (hy.sup hb)).add (hy.size_lim hb (hx.sup ha)), ?_⟩
  obtain ⟨_,p,q,s,t⟩ := (hx.control.and (ha.control.and (hy.control.and hb.control))).exists
  exact (eventually_ge_atTop 2).mono fun _ hJ => p.rect_le_size q s t hJ

end OAI.NumberTheory.BSD.RADCOM.Moment.Desk
