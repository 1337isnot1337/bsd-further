/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.Shear

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR Equiv

namespace OneTable

variable {G : Geo .single} {A B C : Reg .single}

/-- Workspace table of permutations, indexed by controller value. -/
abbrev Table (B C : Reg .single) : Reg .single :=
  @Reg.of (B () → Perm (C ())) (Reg.anyGroup _) inferInstance

/-- Workspace: offset and table. -/
abbrev Pad (B C : Reg .single) := B ×ₑ Table B C

/-- Full circuit space: source, target, workspace. -/
abbrev All (A B C : Reg .single) := A ×ₑ C ×ₑ Pad B C

/-- Reindex table by offset. -/
def encode (B C : Reg .single) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => k (b - z))
  invFun := fun (c, z, k) => (c, z, fun b => k (b + z))
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Apply entry indexed by the current offset. -/
def readZ (B C : Reg .single) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (k z c, z, k)
  invFun := fun (c, z, k) => ((k z).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Update table by postcomposition with fixed permutations. -/
def update (p : B () → Perm (C ())) : Gate (C ×ₑ Pad B C) (C ×ₑ Pad B C) := fun _ => {
  toFun := fun (c, z, k) => (c, z, fun b => p b * k b)
  invFun := fun (c, z, k) => (c, z, fun b => (p b)⁻¹ * k b)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- Apply entry indexed by controller value. -/
def readU (u : Value A B) : Gate (All A B C) (All A B C) := fun i => {
  toFun := fun (a, c, z, k) => (a, k (u i a) c, z, k)
  invFun := fun (a, c, z, k) => (a, (k (u i a)).symm c, z, k)
  left_inv := by intro; simp
  right_inv := by intro; simp
}

/-- If two changes of coordinates agree at `x` and turn `g` into a gate fixing `y`,
the displacement is at most twice the distance from their common image to `y`. -/
private lemma disp_of_fixed (x : G A) (y : G B) (g : Gate A A) (p q : Gate A B) (k : Gate B B)
    (comm : g.trans p = q.trans k) (same : p.act x = q.act x) (fix : k.act y = y) :
    g.disp x ≤ 2 * dist y (q.act x) := by
  rw [Gate.disp, ← p.dist_act, ← Gate.act_trans, comm, Gate.act_trans, same]
  simpa only [Gate.disp, fix, dist_self, zero_add, dist_comm _ y] using k.disp_le (q.act x) y

lemma read (C : Reg .single) (x : G A) (u : Value A B) (t : ℝ) :
    (readU (C := C) u).disp (x ⊗ₑ anchor t) ≤ 2 * disp x u (anchor t) := by
  let v := Value.inr C _ ∘ₑ (Value.inl _ (Table B C) ∘ₑ u)
  have cost : disp x v (anchor t) = disp x u (anchor t) := by
    dsimp [v]
    rw [← tensor_anchor, disp_inr, anch, ← tensor_anchor, disp_inl]
  -- After reindexing the table and adding u to the offset, readZ reads entry u.
  let shiftTable := ((Gate.refl A).prod (encode B C)).trans (Gate.shear v)
  have h := disp_of_fixed (x ⊗ₑ anchor t) (x ⊗ₑ anchor t) (readU u) shiftTable shiftTable
    ((Gate.refl A).prod (readZ B C)) (Gate.ext (by simp [shiftTable, v, encode, readZ, readU]))
    rfl (by simp)
  rw [← cost]
  simpa [shiftTable, disp, Gate.disp] using h

lemma control (x : G A) (u : Value A B)
    (p : ∀ i, B i → Perm (C i)) (t : ℝ) :
    (Gate.ctrl (fun i a => p i (u i a))).disp (x ⊗ₑ anchor t) ≤ 4 * disp x u (anchor t) := by
  -- Updating k to p * k cancels the controlled permutation in the inverse lookup.
  let advance := (Gate.refl A).prod (update (B := B) (C := C) (p ()))
  let undo := (readU (C := C) u).symm
  let regroup := Gate.assoc A C (Pad B C)
  rw [← Gate.disp_prod_left _ _ (anch G (Pad B C) t)]
  refine (disp_of_fixed _ (x ⊗ₑ anchor t) _ ((regroup.trans advance).trans undo)
    (regroup.trans undo) advance ?_ ?_ ?_).trans ?_
  · apply Gate.ext
    rintro ⟨⟩
    simp [regroup, advance, undo, readU, update]
    intro a b k
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  · simp [regroup, advance, anch]
  · simp [advance]
  · simp only [regroup, Gate.act_trans, Gate.act_assoc, anch, tensor_anchor]
    change 2 * (readU (C := C) u).symm.disp (x ⊗ₑ anchor t) ≤ _
    rw [Gate.disp_symm]
    linarith [read C x u t]

end OneTable

/-- Control principle (EA) on single-scale labels. -/
instance (G : Geo .single) : EA G where
  bound x f p t := (OneTable.control x f p t).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (disp_nonneg ..))

end OAI.NumberTheory.HeckeWeil.Ent
