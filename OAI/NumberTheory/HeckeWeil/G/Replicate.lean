/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Power

/-!
# Recoding by tensor powers

A monoidal recoding of frames obtained by running gates on each
of n replicas in parallel. The corresponding map on points
(tensor powers) respects gates and tensor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

variable {F : Frame}

variable {W : Web F} {A B : F}

lemma powRecode_map_succ (n : ℕ) (g : A ⟶ᵍ B) :
    (powRecode F (n + 1)).map g = g ⊠ᵍ (powRecode F n).map g := rfl

lemma powRecode_zip_succ (n : ℕ) (A B : F) :
    (powRecode F (n + 1)).zip A B =
      F.shuffle _ _ _ _ ≫ᵍ F.id _ ⊠ᵍ (powRecode F n).zip A B := rfl

lemma powPt_act (g : A ⟶ᵍ B) (x : W A) (n : ℕ) :
    powPt (g ▷ᵍ x) n = (powRecode F n).map g ▷ᵍ powPt x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_map_succ, powPt_succ]
    exact (W.act_par ..).symm

lemma powPt_ten (x : W A) (y : W B) (n : ℕ) :
    powPt (x ⊗ᵍ y) n =
      (powRecode F n).zip A B ▷ᵍ (powPt x n ⊗ᵍ powPt y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, ih, powRecode_zip_succ, powPt_succ, powPt_succ,
      Web.act_seq, Web.act_shuffle, Web.act_par, Web.act_id]

end OAI.NumberTheory.HeckeWeil.G
