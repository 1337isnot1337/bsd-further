/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Rel

/-!
# Functional relations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

namespace Obj.Sub

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y : C.Obj}

structure IsGraph (R : (X ×ₕ Y).Sub) (s : Obs G) : Prop where
  total : ∀ x : X.El s, ∃ y, x.pair y ∈ₕ R
  single : ∀ ⦃x : X.El s⦄ ⦃y z⦄, x.pair y ∈ₕ R → x.pair z ∈ₕ R → y = z

variable {R : (X ×ₕ Y).Sub}

theorem isGraph_iff :
    R.IsGraph s ↔ ⊤ ⊆[s] R.dom ∧ R.vert ⊆[s] ⊥ := by
  constructor
  · intro h
    exact ⟨fun x _ => mem_dom.mpr (h.total x), fun _ hy =>
      mem_bot.mpr (h.single (mem_vert.mp hy) (by simp))⟩
  · rintro ⟨h,k⟩
    refine ⟨fun _ => mem_dom.mp (h mem_top), ?_⟩
    intro x y z hy hz
    apply sub_eq_zero.mp (mem_bot.mp (k (mem_vert.mpr ?_)))
    rw [show El.pair 0 (y-z) = x.pair y - x.pair z by ext <;> simp]
    exact R.sub_mem hy hz

/-- At any observation, functionality is equivalent to negligible error in adjunction.
Testing the two extreme pairs isolates the domain and vertical errors separately. -/
theorem isGraph_iff_leak (R : (X ×ₕ Y).Sub) (s : Obs G) :
    R.IsGraph s ↔ ∀ (U : X.Sub) (V : Y.Sub),
      s.Vanish ((R.relImage U).leak V - U.leak (R.relPreimage V)) := by
  rw [isGraph_iff]
  constructor
  · rintro ⟨total, single⟩ U V
    have domain : U ⊆[s] R.dom := (LeAt.of_le le_top).trans total
    have vertical : R.vert ⊆[s] V := single.trans (LeAt.of_le bot_le)
    rw [leak_relImage_eq]
    rtrop only [leAt_iff_vanish.mp domain, leAt_iff_vanish.mp vertical]
  · intro test
    constructor
    · have domain := test ⊤ ⊤
      rw [leak_relImage_eq, leak_eq_zero.mpr le_top, zero_sub] at domain
      apply leAt_iff_vanish.mpr
      rtrop only [domain]
    · have vertical := test ⊥ ⊥
      rw [leak_relImage_eq, leak_eq_zero.mpr bot_le, sub_zero] at vertical
      exact leAt_iff_vanish.mpr vertical

/-- At the finest observation the splice conserves dimension exactly. -/
theorem isGraph_iff_dim (R : (X ×ₕ Y).Sub) :
    R.IsGraph ⊤ ↔ ∀ (U : X.Sub) (V : Y.Sub),
      (U ⊓ R.relPreimage V).dim + (R.relImage U ⊔ V).dim = U.dim + V.dim := by
  rw [isGraph_iff_leak]
  refine forall_congr' fun U => forall_congr' fun V => ?_
  rw [vanish_top, sub_eq_zero, leak_eq, leak, sub_eq_sub_iff_add_eq_add, add_comm]

theorem IsGraph.atObs (h : R.IsGraph ⊤) (s : Obs G) : R.IsGraph s := by
  rw [isGraph_iff] at *
  exact ⟨.of_le (leAt_top.mp h.1), .of_le (leAt_top.mp h.2)⟩

theorem isGraph_of_iff (f : X.El s → Y.El s)
    (h : ∀ x y, x.pair y ∈ₕ R ↔ f x = y) : R.IsGraph s where
  total x := ⟨_,(h x _).mpr rfl⟩
  single := fun _ _ _ ha hb => ((h _ _).mp ha).symm.trans ((h _ _).mp hb)

namespace IsGraph

def run (h : R.IsGraph s) (x : X.El s) : Y.El s := (h.total x).choose

variable (h : R.IsGraph s)

theorem mem (x : X.El s) : x.pair (h.run x) ∈ₕ R := (h.total x).choose_spec

theorem mem_iff {x : X.El s} {y} : x.pair y ∈ₕ R ↔ h.run x = y :=
  ⟨fun k => h.single (h.mem _) k, by rintro rfl; exact h.mem x⟩

@[simp] theorem run_zero : h.run 0 = 0 := h.mem_iff.mp (by simp)
@[simp] theorem run_add (x y : X.El s) : h.run (x+y) = h.run x + h.run y := by
  apply h.mem_iff.mp
  convert R.add_mem (h.mem x) (h.mem y) using 1
  ext <;> simp

@[simp] theorem run_neg (x : X.El s) : h.run (-x) = -h.run x :=
  eq_neg_of_add_eq_zero_left (by rw [← run_add]; simp)

@[simp] theorem run_sub (x y : X.El s) : h.run (x-y) = h.run x - h.run y := by
  simp [sub_eq_add_neg]

@[legal] theorem legal_run : Legal (@run G kx C s) := by
  legal_intro I X hX Y hY R hR h hh x hx
  obtain ⟨y,hy,m⟩ := Sub.lift_dom R x (fun i => mem_dom.mpr ((h i).total _))
  rw [funext fun i => (h i).mem_iff.mp (m i)]
  exact plot_iff_legal.mpr hy

end IsGraph

end Obj.Sub
end OAI.NumberTheory.RankCircuits.HX
