/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.AtTopBotIxx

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

variable {X : Type*} [Flags X] [CutTheory X]

lemma isFil_iInf_left (g : ℝ → Obj X) (l u : ℝ)
    (hlo : ∀ t < l, g t = ⊤) (hhi : ∀ t, u < t → g t = ⊥) :
    IsFil (fun t => ⨅ s < t, g s) := by
  let f (t : ℝ) := ⨅ s < t, g s
  have ha : Antitone f := fun _ _ h => biInf_mono fun _ hu => hu.trans_le h
  refine isFil_bounded f ha ?_ l u ?_ ?_
  · intro t
    apply continuousWithinAt_Iio_iff_Iic.mp
    rw [ContinuousWithinAt, ← tendsto_comp_coe_Iio_atTop]
    have h := tendsto_atTop_iInf (f := fun s : Iio t => f s) (fun _ _ h => ha h)
    have e : (⨅ s < t, f s) = f t := by
      refine le_antisymm (le_iInf₂ fun s hs => ?_) (le_iInf₂ fun _ h => ha h.le)
      obtain ⟨y, hy, hy'⟩ := exists_between hs
      exact iInf₂_le_of_le y hy' (iInf₂_le s hy)
    rw [← e]
    rwa [iInf_subtype] at h
  · exact fun _ ht => top_unique (le_iInf₂ fun _ h => (hlo _ (h.trans_le ht)).ge)
  · intro t ht
    obtain ⟨s, hs, hs'⟩ := exists_between ht
    exact bot_unique (iInf₂_le_of_le _ hs' (hhi _ hs).le)

lemma encode_chain {C : Set (Obj X)} (hc : IsChain (· ≤ ·) C) :
    ∃ x : X, ∀ U ∈ C, cut x (-len U) = U := by
  let D := insert ⊤ C
  have hd : IsChain (· ≤ ·) D := hc.insert fun _ _ _ => .inr le_top
  let S s := {U ∈ D | s ≤ -len U}
  let g s := ⨆ U : S s, U.val
  let f (t : ℝ) := ⨅ s < t, g s
  have k : IsFil f := isFil_iInf_left (X := X) g (-len (⊤ : Obj X)) 0
    (fun s h => top_unique (le_iSup (fun V : S s => V.val) ⟨⊤, mem_insert _ _, h.le⟩))
    (fun s h => bot_unique (iSup_le fun U =>
      False.elim (h.not_ge (U.2.2.trans (neg_nonpos.mpr (len_nonneg _))))))
  obtain ⟨x, e⟩ := exists_cut f k
  refine ⟨x, fun U hu => ?_⟩
  rw [e]
  have le : U ≤ f (-len U) :=
    le_iInf₂ fun s hs => le_iSup (fun V : S s => V.val) ⟨U, mem_insert_of_mem _ hu, hs.le⟩
  refine (eq_of_len le ?_).symm
  by_contra! ne
  obtain ⟨s, h₁, h₂⟩ := exists_between (neg_lt_neg ne)
  have : Nonempty (S s) := ⟨⟨U, mem_insert_of_mem _ hu, h₂.le⟩⟩
  have : Std.Total (α := ↥(S s)) (· ≤ ·) := ⟨fun a b => hd.total a.2.1 b.2.1⟩
  have tg : Tendsto (fun U : S s => U.val) atTop (𝓝 (g s)) :=
    tendsto_atTop_iSup (fun _ _ h => h)
  exact h₁.not_ge ((ge_of_tendsto' tg.len.neg fun U => U.2.2).trans
    (neg_le_neg (len_mono (show f (-len U) ≤ g s from iInf₂_le s h₂))))

end OAI.NumberTheory.HeckeWeil.AR
