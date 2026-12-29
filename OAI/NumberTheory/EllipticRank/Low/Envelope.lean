/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G : Scale} {P : NSA.Obj.{0}} {s : HFinset P} [G.Light s] {D : G.R}
    {K : Sig G} {A B : K.Wire}

section
variable {C : HX G K}

def rink (U V : C.Zone A) := U.leak V + V.leak U

theorem rink_nonneg (U V : C.Zone A) : 0 ≤ rink U V :=
  add_nonneg (U.leak_nonneg V) (V.leak_nonneg U)

@[simp] theorem rink_self (U : C.Zone A) : rink U U = 0 := by simp [rink]

theorem rink_prod (U V : C.Zone A) (W Z : C.Zone B) :
    rink (U.prod W) (V.prod Z) = rink U V + rink W Z := by
  simp only [rink,Zone.leak_prod]
  ring

theorem rink_tri (U V W : C.Zone A) : rink U W ≤ rink U V + rink V W := by
  unfold rink
  linarith [U.leak_triangle V W,W.leak_triangle V U]

-- Cf. RC Por Refund in subspaces
theorem leak_grade (U V : C.Zone A) (f : K.Arr A B) :
    (U.ker f).leak (V.ker f) + (U.image f).leak (V.image f) ≤ U.leak V := by
  have k : (U ⊓ V).ker f ≤ U.ker f ⊓ V.ker f := by
    rw [Zone.le_iff]
    simp only [Zone.mem_inf,Zone.mem_ker]
    rintro _ ⟨⟨h,w⟩,e⟩; exact ⟨⟨h,e⟩,w,e⟩
  have i : (U ⊓ V).image f ≤ U.image f ⊓ V.image f := le_inf
    (Zone.image_mono _ inf_le_left) (Zone.image_mono _ inf_le_right)
  unfold Zone.leak
  linarith [Zone.dim_mono k,Zone.dim_mono i,U.dim_ker_add_image f,(U ⊓ V).dim_ker_add_image f]

theorem rink_grade (U V : C.Zone A) (f : K.Arr A B) :
    rink (U.ker f) (V.ker f) + rink (U.image f) (V.image f) ≤ rink U V := by
  unfold rink; linarith [leak_grade U V f, leak_grade V U f]

end

def back (q : QBar G P s D K) (U : q.C.Zone A) (f : K.Arr A B) :=
  Scale.sumOn s (fun p => D * (U.image f).dim - ((q.red p U).image f).dim)

def factor (_q : QBar G P s D K) := Scale.sumOn s (fun _ => D)

theorem factor_nonneg (q : QBar G P s D K) : 0 ≤ factor q :=
  Scale.sumOn_nonneg s (by legal) fun _ _ => q.depth_nonneg

theorem back_lip (q : QBar G P s D K) (U V : q.C.Zone A) (f : K.Arr A B) :
    back q U f ≤ back q V f + factor q * rink U V := by
  unfold back factor
  rw [mul_comm (Scale.sumOn _ _), ← Scale.sumOn_mul, ← Scale.sumOn_add]
  · refine Scale.sumOn_mono s (by legal) (by legal) fun p hp => ?_
    have cold := ((U.image f).dim_le_add_leak (V.image f)).trans
      (add_le_add le_rfl (U.leak_image_le V f))
    have vc := q.leak_red_le p V U
    rw [QBar.active, ite_eq_left hp] at vc
    have hot := (((q.red p V).image f).dim_le_add_leak ((q.red p U).image f)).trans
      (add_le_add le_rfl ((Zone.leak_image_le ..).trans vc))
    unfold rink
    linarith [mul_le_mul_of_nonneg_left cold q.depth_nonneg]
  all_goals legal
