/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Game.Tent

/-!
## The test game and its value

For each threshold `z` minimize the sum of two testing costs on a lattice interval.
This is the level-set form of the thermal variational problem (the integrated value
on the whole lattice plays the rôle of `exp m`). It makes the superadditive budget
and exact splitting at an optimizer particularly transparent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open Real MeasureTheory

/-- A pair of masses, submodular on the incoming side and supermodular outgoing. -/
structure Game (p : Param) (L : Type*) [Lattice L] where
  a : L → ℝ
  b : L → ℝ
  mono_a : Monotone a
  mono_b : Monotone b
  sub_a : Submod a
  sup_b : Supermod b

namespace Game
variable {p : Param} {L : Type*} [Lattice L] (g : Game p L) (I : Seg L)

/-- Objective for finding the minimizer, independently of interval endpoints. -/
def obj (z : ℝ) (x : L) := exp (K p * z) * g.a x - g.b x

/-- Cost to be minimized. -/
def cost (z : ℝ) (x : L) :=
  exp (z / ρ p) * (g.a x - g.a I.fst) + exp (-z / θ p) * (g.b I.snd - g.b x)

/-- Optimal risk at threshold z. -/
def risk (z : ℝ) := ⨅ x : I, g.cost I z x

/-- Integrated risk. -/
def value := ∫ z, g.risk I z

lemma obj_sub (z : ℝ) : Submod (g.obj z) := by
  intro x y
  unfold obj
  linear_combination exp (K p * z) * g.sub_a x y + g.sup_b x y

lemma d_obj (z : ℝ) : I.d (g.obj z) = exp (K p * z) * I.d g.a - I.d g.b := by
  unfold Seg.d obj; ring

lemma mono_d_obj : Monotone (fun z => I.d (g.obj z)) := by
  intro z w h
  simp only [d_obj]
  have := I.d_nonneg g.mono_a
  have := K_pos p
  gcongr

lemma cost_nn (z : ℝ) {x : L} (h : x ∈ I) : 0 ≤ g.cost I z x :=
  add_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_a h.1)))
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (g.mono_b h.2)))

lemma cost_eq (z : ℝ) {x : L} (h : x ∈ I) :
    g.cost I z x = exp (z / ρ p) * (I.left h).d g.a + exp (-z / θ p) * (I.right h).d g.b := rfl

lemma cost_fst (z : ℝ) : g.cost I z I.fst = exp (-z / θ p) * I.d g.b := by
  simp [cost, Seg.d]

lemma cost_snd (z : ℝ) : g.cost I z I.snd = exp (z / ρ p) * I.d g.a := by
  simp [cost, Seg.d]

lemma cost_obj (z : ℝ) (x : L) :
    g.cost I z x = exp (-z / θ p) * (g.obj z x - g.obj z I.fst + I.d g.b) := by
  unfold cost obj Seg.d
  rw [show z / ρ p = -z / θ p + K p * z by unfold K; ring, exp_add]
  ring

lemma cost_cmp {z : ℝ} {x y : L} :
    g.cost I z x ≤ g.cost I z y ↔ g.obj z x ≤ g.obj z y := by
  simp [cost_obj, exp_pos]

lemma cost_bddBelow (z : ℝ) : BddBelow (Set.range fun x : I => g.cost I z x) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact g.cost_nn I z x.property

lemma risk_le_cost (z : ℝ) {x : L} (h : x ∈ I) : g.risk I z ≤ g.cost I z x :=
  ciInf_le (g.cost_bddBelow I z) ⟨x, h⟩

lemma le_risk {z t : ℝ} (h : ∀ x ∈ I, t ≤ g.cost I z x) : t ≤ g.risk I z := by
  haveI : Nonempty ↥I := I.coe_nonempty.to_subtype
  exact le_ciInf fun x => h x x.property

lemma risk_nn (z : ℝ) : 0 ≤ g.risk I z := g.le_risk I fun _ => g.cost_nn I z

lemma value_nn : 0 ≤ g.value I := integral_nonneg (g.risk_nn I)

/-- An optimal test in I. -/
structure Opt (z : ℝ) (x : L) : Prop where
  mem : x ∈ I
  le {y} : y ∈ I → g.obj z x ≤ g.obj z y

lemma Opt.risk {g : Game p L} {I : Seg L} {z : ℝ} {x : L} (h : g.Opt I z x) :
    g.risk I z = g.cost I z x :=
  le_antisymm (g.risk_le_cost I z h.mem)
    (g.le_risk I fun _ hy => (g.cost_cmp I).mpr (h.le hy))

/-- The infimum of the continuous test costs is upper semicontinuous in the threshold. -/
lemma risk_upperSemicontinuous : UpperSemicontinuous (g.risk I) := by
  refine upperSemicontinuous_ciInf (f := fun (x : I) z => g.cost I z x)
    (g.cost_bddBelow I) ?_
  intro x
  apply Continuous.upperSemicontinuous
  unfold cost
  fun_prop

lemma risk_meas : Measurable (g.risk I) :=
  (g.risk_upperSemicontinuous I).measurable

lemma risk_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) (z : ℝ) :
    g.risk I z ≤ tent p 0 0 z * r := by
  have hr := (I.d_nonneg g.mono_a).trans ha
  simp only [tent, sub_zero, zero_sub, min_mul_of_nonneg _ _ hr, le_min_iff]
  constructor
  · refine (g.risk_le_cost I z I.snd_mem).trans ?_
    rw [cost_snd]; gcongr
  · refine (g.risk_le_cost I z I.fst_mem).trans ?_
    rw [cost_fst]; gcongr

lemma risk_int : Integrable (g.risk I) := by
  refine ((integrable_tent p 0 0).mul_const (max (I.d g.a) (I.d g.b))).mono'
    (g.risk_meas I).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (g.risk_nn I z)]
  exact g.risk_le I (le_max_left ..) (le_max_right ..) z

lemma value_le {r : ℝ} (ha : I.d g.a ≤ r) (hb : I.d g.b ≤ r) :
    g.value I ≤ r := by
  refine (integral_mono (g.risk_int I) ((integrable_tent p 0 0).mul_const r)
    (g.risk_le I ha hb)).trans ?_
  rw [integral_mul_const, integral_tent_zero, one_mul]

lemma value_mono (g' : Game p L) (ha : ∀ J : Seg L, J.d g.a ≤ J.d g'.a)
    (hb : ∀ J : Seg L, J.d g.b ≤ J.d g'.b) : g.value I ≤ g'.value I := by
  refine integral_mono (g.risk_int I) (g'.risk_int I) fun z =>
    ciInf_mono (g.cost_bddBelow I z) fun x => ?_
  rw [g.cost_eq I z x.property, g'.cost_eq I z x.property]
  gcongr
  · exact ha _
  · exact hb _

lemma opt_fst {z : ℝ} :
    g.Opt I z I.fst ↔ ∀ x (h : x ∈ I), 0 ≤ (I.left h).d (g.obj z) := by
  exact ⟨fun H _ h => sub_nonneg.mpr (H.le h),
    fun H => ⟨I.fst_mem, fun h => sub_nonneg.mp (H _ h)⟩⟩

lemma opt_snd {z : ℝ} :
    g.Opt I z I.snd ↔ ∀ x (h : x ∈ I), (I.right h).d (g.obj z) ≤ 0 := by
  exact ⟨fun H _ h => sub_nonpos.mpr (H.le h),
    fun H => ⟨I.snd_mem, fun h => sub_nonpos.mp (H _ h)⟩⟩

variable {g I} {w z : ℝ} {x y : L}

lemma Opt.higher (h : g.Opt I z I.fst) (hz : z ≤ w) : g.Opt I w I.fst := by
  rw [opt_fst] at *
  exact fun x hx => (h x hx).trans (g.mono_d_obj _ hz)

lemma Opt.lower (h : g.Opt I z I.snd) (hz : w ≤ z) : g.Opt I w I.snd := by
  rw [opt_snd] at *
  exact fun x hx => (g.mono_d_obj _ hz).trans (h x hx)

lemma Opt.restrict (h : g.Opt I z x) {J} (hJ : J ≤ I) (hx : x ∈ J) :
    g.Opt J z x :=
  ⟨hx, fun hy => h.le (I.mem_mono hJ hy)⟩

lemma Opt.left (h : g.Opt I z x) : g.Opt (I.left h.mem) z (I.left h.mem).snd :=
  h.restrict (I.left_le _) (I.left _).snd_mem

lemma Opt.right (h : g.Opt I z x) : g.Opt (I.right h.mem) z (I.right h.mem).fst :=
  h.restrict (I.right_le _) (I.right _).fst_mem

lemma Opt.antitone (hx : g.Opt I z x) (hy : g.Opt I w y) (ha : StrictMono g.a)
    (hz : z < w) : y ≤ x := by
  by_contra h
  have hm := ha (lt_of_le_of_ne inf_le_right (mt inf_eq_right.mp h))
  have he : exp (K p * z) < exp (K p * w) := by have := K_pos p; gcongr
  have hs := g.obj_sub z x y
  have h₁ := hx.le (I.sup_mem hx.mem hy.mem)
  have h₂ := hy.le (I.inf_mem hx.mem hy.mem)
  unfold obj at hs h₁ h₂
  linarith only [hs, h₁, h₂, mul_pos (sub_pos.mpr he) (sub_pos.mpr hm)]

variable (g I)

lemma risk_superadd (hx : x ∈ I) (z : ℝ) :
    g.risk (I.left hx) z + g.risk (I.right hx) z ≤ g.risk I z := by
  refine g.le_risk I fun y hy => ?_
  have hi : x ⊓ y ∈ I.left hx := ⟨(I.inf_mem hx hy).1, inf_le_left⟩
  have hs : x ⊔ y ∈ I.right hx := ⟨le_sup_left, (I.sup_mem hx hy).2⟩
  refine (add_le_add (g.risk_le_cost _ z hi) (g.risk_le_cost _ z hs)).trans ?_
  simp only [cost_obj, Seg.d, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
  linear_combination exp (-z / θ p) * g.obj_sub z x y

lemma budget : Budget g.value := by
  refine ⟨g.value_nn, fun I x hx => ?_⟩
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  exact integral_mono ((g.risk_int _).add (g.risk_int _)) (g.risk_int _) (g.risk_superadd I hx)

variable {g I}

lemma Opt.risk_split (h : g.Opt I z x) (w : ℝ) :
    g.risk (I.left h.mem) w + g.risk (I.right h.mem) w = g.risk I w := by
  apply le_antisymm (g.risk_superadd I h.mem w)
  haveI : ∀ J : Seg L, Nonempty ↥J := fun J => J.coe_nonempty.to_subtype
  refine le_ciInf_add_ciInf fun u v => ?_
  -- Adding back the cost at the cut cancels both internal endpoints.
  have cancel : g.cost (I.left h.mem) w u + g.cost (I.right h.mem) w v + g.cost I w x =
      g.cost I w u + g.cost I w v := by
    simp only [cost, Seg.left_fst, Seg.left_snd, Seg.right_fst, Seg.right_snd]
    ring
  rw [← add_le_add_iff_right (g.cost I w x), cancel]
  -- At threshold w the cut is still optimal on one of the two subintervals.
  rcases le_total z w with hw | hw
  · exact add_le_add (g.risk_le_cost I w (I.mem_mono (I.left_le _) u.property))
      ((g.cost_cmp I).mpr ((h.right.higher hw).le v.property))
  · rw [add_comm (g.risk I w)]
    exact add_le_add ((g.cost_cmp I).mpr ((h.left.lower hw).le u.property))
      (g.risk_le_cost I w (I.mem_mono (I.right_le _) v.property))

lemma Opt.value_split (h : g.Opt I z x) :
    g.value (I.left h.mem) + g.value (I.right h.mem) = g.value I := by
  unfold value
  rw [← integral_add (g.risk_int _) (g.risk_int _)]
  simp_rw [h.risk_split]

end Game
end OAI.NumberTheory.ShaFiniteness.Thermal
