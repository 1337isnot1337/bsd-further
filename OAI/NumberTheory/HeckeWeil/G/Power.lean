/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Recode
public import OAI.NumberTheory.HeckeWeil.G.Web

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Powers with right bracketing

We include the unit even at positive exponents.
-/

variable {F : Frame}

namespace Recode

/-- Empty replication (constant unit register). -/
abbrev nil (F : Frame) : Recode F F where
  obj _ := F.unit
  map _ := F.id _
  zip _ _ := F.unitor _
  start := F.id _
  map_id _ := rfl
  map_seq _ _ := by simp
  zip_par _ _ := by simp
  zip_swap _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_assoc _ _ _ := F.faithful fun _ _ => Subsingleton.elim ..
  zip_unitor _ := F.faithful fun _ _ => Subsingleton.elim ..

/-- Prepend one copy to the recoding. -/
abbrev cons (r : Recode F F) : Recode F F where
  obj A := A ▣ r A
  map g := g ⊠ᵍ r.map g
  zip A B := F.shuffle _ _ _ _ ≫ᵍ F.id (A ▣ B) ⊠ᵍ r.zip A B
  start := (F.unitor F.unit)⁻¹ᵍ ≫ᵍ F.id _ ⊠ᵍ r.start
  map_id _ := by rw [map_id, Frame.par_id]
  map_seq _ _ := by rw [map_seq, Frame.par_seq]
  zip_par _ _ := by chase_gate
  zip_swap _ _ := by chase_gate
  zip_assoc _ _ _ := by chase_gate
  zip_unitor _ := by chase_gate

end Recode

/-- Start at the unit and prepend one replica at each step.
The gate acts on all replicas in parallel. -/
abbrev powRecode (F : Frame) : ℕ → Recode F F :=
  Nat.rec (motive := fun _ => Recode F F) (.nil F) fun _ r => r.cons

/-- The register power is the object part of the same recoding. -/
@[implicit_reducible] def powReg (A : F) (n : ℕ) : F := powRecode F n A

variable {A : F} {W : Web F}

/-- Tensor power. -/
def powPt (x : W A) : (n : ℕ) → W (powReg A n)
  | 0 => 0
  | n + 1 => x ⊗ᵍ powPt x n

@[simp] theorem powPt_zero (x : W A) : powPt x 0 = 0 := rfl

theorem powPt_succ (x : W A) (n : ℕ) : powPt x (n + 1) = x ⊗ᵍ powPt x n := rfl

end OAI.NumberTheory.HeckeWeil.G
