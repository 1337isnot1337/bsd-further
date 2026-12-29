/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s : Set ι}

abbrev view (s : Set ι) : G →* (∀ i : s, X i) :=
  MonoidHom.pi fun i => b.get i

lemma continuous_view (s) : Continuous (b.view s) :=
  continuous_pi fun i => b.continuous_get i

/-- Extend a tuple on a finite set by the identity off that set. -/
lemma exists_zone_view (h : s.Finite) (x : ∀ i : s, X i) :
    ∃ g : b.zone s, b.view s g = x := by
  classical
  let y (i : ι) : X i := if hi : i ∈ s then x ⟨i, hi⟩ else 1
  have outside (i) (hi : i ∉ s) : y i = 1 := dite_eq_right hi
  obtain ⟨g, hg⟩ := b.fill y (h.eventually_cofinite_notMem.mono fun i hi => by
    rw [outside i hi]
    exact one_mem _)
  refine ⟨⟨g, fun i hi => (hg i).trans (outside i hi)⟩, ?_⟩
  exact funext fun i => (hg i).trans (dite_eq_left i.property)

/-- Restriction to a finite set identifies its zone with the coordinate product. -/
def zoneView (h : s.Finite) : b.zone s ≃ₜ* (∀ i : s, X i) := by
  choose extend he using b.exists_zone_view h
  refine {
    toFun := fun g => b.view s g
    invFun := extend
    left_inv := fun g => Subtype.ext (b.agree_zone (extend _).property g.property
      fun i hi => congrFun (he (b.view s g)) ⟨i, hi⟩)
    right_inv := he
    map_mul' := fun _ _ => map_mul (b.view s) _ _
    continuous_toFun := (b.continuous_view s).comp continuous_subtype_val
    continuous_invFun := ?_
  }
  refine continuous_induced_rng.mpr (b.rip.continuous_of_late
    (f := fun x => (extend x : G)) (fun i => ?_) ?_)
  · by_cases hi : i ∈ s
    · exact (continuous_apply (⟨i, hi⟩ : s)).congr fun x => (congrFun (he x) ⟨i, hi⟩).symm
    · exact continuous_const.congr fun x => ((extend x).property i hi).symm
  · filter_upwards [h.eventually_cofinite_notMem] with i hi x
    rw [(extend x).property i hi]
    exact one_mem _

end OAI.NumberTheory.RankCircuits.LT.Bank
