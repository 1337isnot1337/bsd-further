/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Continuous

/-!
# Transport and uniform costs

Pull back direct sum estimates along an isometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

variable {F : Type}

omit [Finite X] [NormedAddCommGroup E] in
lemma map_supp [DecidableEq E] {L : Layout F X} {s : Finset F}
    (hl : L.supp ⊆ s) (f : F → E) :
    (L.map f).supp ⊆ ↑(s.image f) := by
  rw [Layout.supp_map, Finset.coe_image]
  exact Set.image_mono hl

omit [NormedAddCommGroup E] in
lemma Fold.map [DecidableEq E] {s : Finset F} {w : ℝ} {f : F → E}
    (h : Fold p (s.image f) w) :
    Fold (p.map f) s w :=
  ⟨h.nonneg, fun hl T => h.bound (map_supp hl f) T⟩

section Price
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma Direct.map (d : Direct C p) {f : F → E} (hf : Isometry f) :
    Direct C (p.map f) where
  rule {X I} _ _ {s L T} hs hl ht := by
    rw [← width_isometry hf]
    refine d.rule (hs.image _) (map_supp hl f) ?_
    intro a ha i j x y hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ht b hb i j x y (hr b rfl)

/-- Pullback by isometry. -/
def Price.pull (P : Price E C) {f : F → E} (hf : Isometry f) : Price F C :=
  (P.rules.map fun x y => (hf.dist_eq x y).le).price (P.direct_book.map hf)

end Price

end OAI.NumberTheory.HeckeWeil.T
