/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Spec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

/-!
## Defining a weak oracle before obtaining a full one

See Spec on the fallback. Just evaluate on the empty world when not Ready.
-/

theorem approx_exists {ι : Type u} (p : ι → Prop) (f : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) (h : ∃ x, p x) (b : ∃ y, ∀ x, p x → f x ≤ y) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x + ε := by
  let scores := f '' {x | p x}
  have nonempty : scores.Nonempty := Set.Nonempty.image f h
  have bounded : BddAbove scores := by
    simpa only [scores, bddAbove_def, Set.forall_mem_image, Set.mem_ofPred_eq] using b
  obtain ⟨_, ⟨x, hx, rfl⟩, near⟩ :=
    exists_lt_of_lt_csSup nonempty (sub_lt_self (sSup scores) he)
  refine ⟨x, hx, fun y hy => ?_⟩
  exact (le_csSup bounded ⟨y, hy, rfl⟩).trans (sub_lt_iff_lt_add.mp near).le

def blank : Worlds := ★((∅ : World))

theorem optimizeBlank (ε : ℝˢ) (he : 0 < ε) :
    ∃ p : Menu ⟶ᵢ Read,
      ∀ m : Menu, (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, f blank ≤ y) →
        p m ∈ m ∧ ∀ f ∈ m, f blank ≤ p m blank + ε := by
  unfold blank
  standardize with he
  choose! pick hpick using fun m : Reader → Prop => approx_exists m (fun f => f ∅) he
  exact ⟨pick, hpick⟩

private def fallback (n : ¬Ready) : Observer Ready where
  eval f := f blank
  realize _ _ _ _ := by
    refine ⟨std (LinearMap.proj (∅ : World) : Form), ?_, fun h => (n h).elim, ?_⟩
    · standardize
      exact ⟨fun _ => rfl, fun _ _ _ h => h ∅ trivial⟩
    · intro f _
      unfold blank
      standardize
      rfl

/-- The additive score error allowed by the relative comparison of gaps. -/
theorem wins_iff_sub_le {x y : ℝˢ} :
    Wins x y ↔ y - x ≤ 1 / precision ^ 2 * (precision - y) := by
  rw [Wins, add_mul, one_mul, ← sub_le_iff_le_add', sub_sub_sub_cancel_left]

private theorem fallback_spec (n : ¬Ready) : Spec (fallback n) where
  opt s _ h := by
    have hp : 0 < precision := lt_of_lt_of_le zero_lt_two (le_max_left ..)
    have he : 0 < 1 / precision ^ 2 := by trop
    obtain ⟨p, pick⟩ := optimizeBlank _ he
    refine ⟨p, fun m hm => ?_⟩
    obtain ⟨ne, box⟩ := Observer.of_around h m hm
    have gap (f) (hf : f ∈ m) : 1 ≤ precision - f blank := (box f hf).1.le
    have upper (f) (hf : f ∈ m) : f blank ≤ precision :=
      sub_nonneg.mp (zero_le_one.trans (gap f hf))
    obtain ⟨mem, near⟩ := pick m ne ⟨precision, upper⟩
    refine ⟨mem, fun f hf => wins_iff_sub_le.mpr ?_⟩
    exact (sub_le_iff_le_add'.mpr (near f hf)).trans (le_mul_of_one_le_right he.le (gap f hf))

theorem has : ∃ ω : Observer Ready, Spec ω := by
  by_cases h : Ready
  · rw [eq_true h]; exact h
  · exact ⟨_,fallback_spec h⟩

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
