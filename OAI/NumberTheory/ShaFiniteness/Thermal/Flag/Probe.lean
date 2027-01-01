/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Change
public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Factor
public import OAI.NumberTheory.ShaFiniteness.Thermal.Interface
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
## Moving a probe into its register
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR

universe u
section
variable [FlagTheory.{u}] {L M : Type u} [RankLat L] [RankLat M] {c : ℝ}

omit [FlagTheory.{u}] in
lemma heatFn_strictMono {a : ℝ} (ha : a ≠ 0) :
    StrictMono (fun t => Real.exp (a * t) / a) := by
  intro s t h
  rcases ha.lt_or_gt with neg | pos
  · exact div_lt_div_of_neg_of_lt neg (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h neg))
  · exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h pos)) pos

/-- Every heated cut occurs in the original flag. Outside the image of
the capped interval, the two end cuts already give top and bottom. -/
private lemma cut_heat_eq {x : F L} (hx : Capped x) {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∃ s, cut (heat a x) t = cut x s := by
  let g (s : ℝ) := Real.exp (a * s) / a
  have hg : StrictMono g := heatFn_strictMono ha
  have recover (s : ℝ) : cut (heat a x) (g s) = cut x s := cut_rescore_apply hg hx s
  obtain ⟨l, r, cap⟩ := hx
  rcases le_or_gt t (g l) with lo | lo
  · refine ⟨l, ?_⟩
    have h := antitone_cut (heat a x) lo
    rw [recover, InCap.cut_top cap le_rfl] at h
    rw [InCap.cut_top cap le_rfl, top_unique h]
  rcases le_or_gt (g (r + 1)) t with hi | hi
  · refine ⟨r + 1, ?_⟩
    have h := antitone_cut (heat a x) hi
    rw [recover, InCap.cut_bot cap (lt_add_one r)] at h
    rw [InCap.cut_bot cap (lt_add_one r), bot_unique h]
  have cont : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (hg.lt_iff_lt.mp (lo.trans hi)).le
    cont.continuousOn (show t ∈ Set.Icc (g l) (g (r + 1)) from ⟨lo.le, hi.le⟩)
  exact ⟨s, hs ▸ recover s⟩

/-- At any nonzero exponent, mass transport tests precisely the intersections
of the chosen cut with the levels of the flag. -/
theorem mass_push_iff {f : L → M} (p : Grade c f) {x : F L} (hx : Capped x)
    {a : ℝ} (ha : a ≠ 0) (U : L) :
    mass a (pushF f x) (f U) = c * mass a x U ↔
      ∀ t, f (cut x t ⊓ U) = f (cut x t) ⊓ f U := by
  have transport : pushF f (heat a x) = heat a (pushF f x) :=
    Push.push_rescore (X := F L) (Y := F M) p.toPush (heatFn_mono a) hx
  unfold mass pot
  rw [mul_left_comm c a, mul_right_inj' ha, ← transport, pair_comm, pair_comm _ (heat a x)]
  rw [Grade.pair_push_ind_iff (X := F L) (Y := F M) p (heat a x) U]
  constructor
  · intro h t
    have ht := h (Real.exp (a * t) / a)
    unfold heat at ht
    rw [cut_rescore_apply (heatFn_strictMono ha) hx] at ht
    exact ht
  · intro h t
    obtain ⟨s, hs⟩ := cut_heat_eq hx ha t
    rw [hs]
    exact h s

end

namespace Input
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L] (D : Input p ι L)

/-- Cuts supported on the abstract probe. -/
def base : CompleteSublattice L := ⨅ j, (D.S.lattice {j}).comap (D.copy j).toOrderIso

lemma base_iff {U} : U ∈ D.base ↔ ∀ j, D.copy j U ∈ D.S.lattice {j} :=
  CompleteSublattice.Family.mem_iInf

lemma copy_on_base {U} (h : U ∈ D.base) (j) : D.copy j U ∈ D.S.lattice {j} :=
  D.base_iff.mp h j

def send (j : ℕ) : F L → F L := pushF (D.copy j)

section
variable (j : ℕ)

lemma cut_send (x t) : cut (D.send j x) t = D.copy j (cut x t) :=
  Push.cut_push (Y := F L) (X := F L) (D.copy j).toPush x t

lemma send_zero : D.send j 0 = 0 :=
  Push.push_zero (X := F L) (Y := F L) (D.copy j).toPush

lemma send_anchor (r) : D.send j (anchor r) = anchor r :=
  Push.push_anchor (X := F L) (Y := F L) (D.copy j).toPush r

lemma send_dil (r x) : D.send j (dil r x) = dil r (D.send j x) :=
  Push.push_dil (X := F L) (Y := F L) (D.copy j).toPush r x

lemma send_shift (x r) : D.send j (shift x r) = shift (D.send j x) r :=
  Push.push_shift (X := F L) (Y := F L) (D.copy j).toPush x r

lemma send_ind (U) : D.send j (indic U) = indic (D.copy j U) :=
  Push.push_ind (X := F L) (Y := F L) (D.copy j).toPush U

lemma send_mono : Monotone (D.send j) :=
  Push.push_mono (X := F L) (Y := F L) (D.copy j).toPush

lemma pair_send (x y) : pair (D.send j x) (D.send j y) = pair x y :=
  (Embed.pair_push (X := F L) (Y := F L) (D.copy j).embed x y).trans (one_mul _)

lemma send_on {x : F L} (h : Lives D.base x) : D.S.On {j} (D.send j x) := by
  intro t
  rw [cut_send]
  exact D.copy_on_base (h t) j

variable {x : F L}

lemma send_bound {a b} (h : InCap a b x) : InCap a b (D.send j x) :=
  Push.push_inCap (X := F L) (Y := F L) (D.copy j).toPush h

lemma send_cap (h : Capped x) : Capped (D.send j x) :=
  Push.push_capped (X := F L) (Y := F L) (D.copy j).toPush h

lemma send_heat (a : ℝ) (h : Capped x) : D.send j (heat a x) = heat a (D.send j x) :=
  Push.push_rescore (X := F L) (Y := F L) (D.copy j).toPush (heatFn_mono a) h

lemma mass_send (a : ℝ) (h : Capped x) (U) :
    mass a (D.send j x) (D.copy j U) = mass a x U := by
  by_cases ha : a = 0
  · simp [ha, mass]
  have e := (D.copy j).embed
  exact ((mass_push_iff e.toGrade h ha U).mpr fun _ => e.inf _ _).trans (one_mul _)

end

lemma probe_lives (l) : Lives D.base (D.probe l) := by
  intro t
  refine D.base_iff.mpr (fun j => ?_)
  rw [← cut_send]
  exact D.copy_on j l t

lemma probe_bound (l) : InCap (-M p) (M p) (D.probe l) := D.bounded l

lemma probe_cap (l) : Capped (D.probe l) := (D.bounded l).capped

/-- The lab used for a fresh increment. -/
def reg (j : ℕ) : Lab p ι L where
  x l := D.send j (D.probe l)
  cap l := D.send_cap j (D.probe_cap l)

lemma reg_bound (j l) : InCap (-M p) (M p) ((D.reg j).x l) :=
  D.send_bound j (D.probe_bound l)

def box (k : ℕ) : CompleteSublattice L := D.S.lattice (Set.Iio k)

lemma box_mono : Monotone D.box := fun _ _ h => D.S.mono (Set.Iio_subset_Iio h)

lemma single_box {j k : ℕ} (h : j < k) : D.S.lattice {j} ≤ D.box k :=
  D.S.mono (Set.singleton_subset_iff.mpr h)

lemma reg_supported {j k : ℕ} (h : j < k) : (D.reg j).Supported (D.box k) :=
  fun l => Lives.mono (D.single_box h) (D.copy_on j l)

end Input
end OAI.NumberTheory.ShaFiniteness.Thermal
