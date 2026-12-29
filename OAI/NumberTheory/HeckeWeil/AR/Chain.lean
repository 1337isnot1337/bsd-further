/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Scores

/-!
# Chains in one coordinate

Any chain in the object lattice fits among the cuts of a single flag.
Use negative length as the parameter where a given object should occur;
fill in antitonically and left-continuously. Thus also two chains fit in
a common score representation (see `ScoreProof`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  let f (t : ℝ) := ⨅ s, ⨅ (_ : s < t), g s
  have bound {s t} (h : s < t) : f t ≤ g s := iInf₂_le s h
  have lower {t U} (hu : U ∈ D) (ht : t ≤ -len U) : U ≤ f t :=
    le_iInf₂ fun s hs => le_iSup (fun V : S s => V.val) ⟨U, hu, hs.le.trans ht⟩
  obtain ⟨af, left⟩ := leftInf_regular id g
  have k : IsFil f := isFil_bounded f af left (-len (⊤ : Obj X)) 0
    (fun _ h => top_unique (lower (mem_insert _ _) h))
    (by
      intro t ht
      obtain ⟨s, h0, h⟩ := exists_between ht
      apply bot_unique
      refine (bound h).trans (iSup_le fun U => ?_)
      exact False.elim (h0.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _)))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  refine (eq_of_len (lower (mem_insert_of_mem _ hu) le_rfl) ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' tg.len.neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (bound h₂))))

end OAI.NumberTheory.HeckeWeil.AR
