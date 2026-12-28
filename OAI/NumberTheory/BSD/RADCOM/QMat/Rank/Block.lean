/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Dimension
public import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic

/-! Rank of block matrices. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ η δ : Type}

section Stack

variable {A : QMat ι κ} {B : QMat η κ} {C : QMat δ κ}

theorem rowSpace_vcat (A : QMat ι κ) (B : QMat η κ) :
    (vcat A B).rowSpace = A.rowSpace ⊔ B.rowSpace := by
  ext v
  simp only [Submodule.mem_sup, mem_rowSpace]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.left, rfl⟩, _, ⟨x.right, rfl⟩, by rw [mul_split x, top_vcat, bot_vcat]⟩
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨hcat x y, hcat_mul_vcat ..⟩

@[simp] theorem vcat_rowLE :
    (vcat A B).RowLE C ↔ A.RowLE C ∧ B.RowLE C := by
  simp only [rowLE_iff_space_le, rowSpace_vcat, sup_le_iff]

@[simp] theorem rowLE_vcat_left (A : QMat ι κ) (B : QMat η κ) :
    A.RowLE (vcat A B) := (vcat_rowLE.mp (.refl _)).1

@[simp] theorem rowLE_vcat_right (A : QMat ι κ) (B : QMat η κ) :
    B.RowLE (vcat A B) := (vcat_rowLE.mp (.refl _)).2

theorem rank_vcat_eq_add :
    (vcat A B).rank = A.rank + B.rank ↔ Disjoint A.rowSpace B.rowSpace :=
  rank_eq_add_iff_of_rowSpace_eq_sup (rowSpace_vcat A B)

theorem rank_vcat_le (A : QMat ι κ) (B : QMat η κ) :
    (vcat A B).rank ≤ A.rank + B.rank := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.rowSpace B.rowSpace
  rw [← rowSpace_vcat, finrank_rowSpace, finrank_rowSpace, finrank_rowSpace] at h
  omega

end Stack

section Stack

variable {A : QMat κ ι} {B : QMat κ η} {C : QMat κ δ}

theorem colSpace_hcat (A : QMat κ ι) (B : QMat κ η) :
    (hcat A B).colSpace = A.colSpace ⊔ B.colSpace := by
  rw [colSpace_eq_sup_iff, adj_hcat, rowSpace_vcat]

@[simp] theorem hcat_colLE :
    (hcat A B).ColLE C ↔ A.ColLE C ∧ B.ColLE C := by
  simp only [colLE_iff_space_le, colSpace_hcat, sup_le_iff]

@[simp] theorem colLE_hcat_left (A : QMat κ ι) (B : QMat κ η) :
    A.ColLE (hcat A B) := (hcat_colLE.mp (.refl _)).1

@[simp] theorem colLE_hcat_right (A : QMat κ ι) (B : QMat κ η) :
    B.ColLE (hcat A B) := (hcat_colLE.mp (.refl _)).2

end Stack

@[simp] theorem disjoint_colSpace_adj_adj {A : QMat ι κ} {B : QMat η κ} :
    Disjoint A.adj.colSpace B.adj.colSpace ↔ Disjoint A.rowSpace B.rowSpace := by
  rw [← disjoint_rowSpace_adj_adj, adj_adj, adj_adj]

/-- Two columns from disjoint column spaces can sum to zero only if both vanish. -/
private theorem mul_eq_zero_of_disjoint_colSpace {A : QMat κ ι} {B : QMat κ η}
    (h : Disjoint A.colSpace B.colSpace) {x : QCol ι} {y : QCol η}
    (he : A * x + B * y = 0) : A * x = 0 ∧ B * y = 0 :=
  Submodule.disjoint_iff_add_eq_zero.mp h
    (mem_colSpace.mpr ⟨x, rfl⟩) (mem_colSpace.mpr ⟨y, rfl⟩) he

section Disjoint

variable {A : QMat ι κ} {B : QMat η κ}

theorem colLE_vcat {X : QMat (ι ⊕ η) δ} (h : Disjoint A.rowSpace B.rowSpace) :
    X.ColLE (vcat A B) ↔ X.top.ColLE A ∧ X.bot.ColLE B := by
  constructor
  · rintro ⟨Y, rfl⟩
    rw [top_mul, bot_mul, top_vcat, bot_vcat]
    exact ⟨mul_colLE .., mul_colLE ..⟩
  · rintro ⟨ht, hb⟩
    -- In the kernel of the adjoint stack, the two summands vanish separately.
    rw [← rowLE_adj_adj, rowLE_iff_kernel]
    intro v hv
    rw [mul_split, left_adj, right_adj, top_vcat, bot_vcat] at hv
    obtain ⟨ha, hc⟩ := mul_eq_zero_of_disjoint_colSpace (disjoint_colSpace_adj_adj.mpr h) hv
    rw [mul_split, left_adj, right_adj, ht.adj.mul_eq_zero ha, hb.adj.mul_eq_zero hc, add_zero]

theorem disjoint_rowSpace_iff :
    Disjoint A.rowSpace B.rowSpace ↔ ∀ v : QRow κ, v.RowLE A → v.RowLE B → v = 0 := by
  simp only [rowLE_iff_mem, Submodule.disjoint_def]

theorem disjoint_rowSpace_iff_split :
    Disjoint A.rowSpace B.rowSpace ↔ ∃ T : QMat κ κ, A * T = A ∧ B * T = 0 := by
  constructor
  · intro h
    have hl : (vcat A 0).ColLE (vcat A B) :=
      (colLE_vcat h).mpr ⟨.refl A, zero_colLE B⟩
    obtain ⟨T, he⟩ := hl
    exact ⟨T, congrArg top he.symm, congrArg bot he.symm⟩
  · rintro ⟨T,ha,hb⟩
    rw [disjoint_rowSpace_iff]
    intro v hv hv'
    have he := hv'.mul_eq_zero hb
    obtain ⟨x,rfl⟩ := hv
    rwa [mul_assoc, ha] at he

theorem Cols.disjoint_rowSpace {s t : Finset κ} (ha : A.Cols s) (hb : B.Cols t)
    (h : Disjoint s t) : Disjoint A.rowSpace B.rowSpace := by
  exact disjoint_rowSpace_iff_split.mpr
    ⟨diagId s, ha.mul_diagId, mul_eq_zero_of_disjoint_support hb (rows_diagId s) h.symm⟩

theorem disjoint_rowSpace_row {v : QRow κ} :
    Disjoint v.rowSpace A.rowSpace ↔ v.RowLE A → v = 0 := by
  rw [disjoint_rowSpace_iff]
  refine ⟨fun h => h _ (.refl _), ?_⟩
  intro h w hw hw'
  by_contra hw0
  have hle : v.rank ≤ w.rank := by rw [rank_row hw0]; exact rank_row_le_one _
  have hz := h ((hw.symm_of_rank_le hle).trans hw')
  rw [hz, rowLE_zero] at hw
  contradiction

variable {C : QMat ι κ}

theorem disjoint_rowSpace_of_rank_add_eq (h : (A+C).rank = A.rank + C.rank) :
    Disjoint A.rowSpace C.rowSpace := by
  refine rank_vcat_eq_add.mp (le_antisymm (rank_vcat_le ..) ?_)
  rw [← h]
  exact ((rowLE_vcat_left _ _).add (rowLE_vcat_right _ _)).rank_le

end Disjoint

section Disjoint

variable {A : QMat κ ι} {B : QMat κ η}

theorem disjoint_colSpace_iff_split :
    Disjoint A.colSpace B.colSpace ↔ ∃ T : QMat κ κ, T * A = A ∧ T * B = 0 := by
  rw [← disjoint_rowSpace_adj_adj, disjoint_rowSpace_iff_split]
  -- If right multiplication by T fixes A.adj and kills B.adj, use T.adj on the left.
  apply adjLinearEquiv.toEquiv.exists_congr
  intro T
  change _ ↔ T.adj * A = A ∧ T.adj * B = 0
  rw [← adj_eq_iff (A := A.adj * T), ← adj_eq_iff (A := B.adj * T),
    adj_mul, adj_mul, adj_adj, adj_adj, adj_zero]

variable {C : QMat κ ι}

theorem rowLE_add_left (h : Disjoint A.colSpace C.colSpace) : A.RowLE (A + C) := by
  rw [rowLE_iff_kernel]
  intro v hv
  rw [add_mul] at hv
  exact (mul_eq_zero_of_disjoint_colSpace h hv).1

theorem rowSpace_add (h : Disjoint A.colSpace C.colSpace) :
    (A+C).rowSpace = A.rowSpace ⊔ C.rowSpace := by
  refine le_antisymm (rowSpace_add_le _ _) (sup_le (rowLE_add_left h).space_le ?_)
  rw [add_comm]
  exact (rowLE_add_left h.symm).space_le

theorem disjoint_colSpace_of_rank_add_eq (h : (A+C).rank = A.rank + C.rank) :
    Disjoint A.colSpace C.colSpace := by
  apply disjoint_rowSpace_adj_adj.mp
  apply disjoint_rowSpace_of_rank_add_eq
  simpa only [← adj_add, rank_adj] using h

end Disjoint

theorem rank_add_eq {A B : QMat ι κ} :
    (A+B).rank = A.rank + B.rank ↔
      Disjoint A.rowSpace B.rowSpace ∧ Disjoint A.colSpace B.colSpace :=
  ⟨fun h => ⟨disjoint_rowSpace_of_rank_add_eq h, disjoint_colSpace_of_rank_add_eq h⟩,
    fun ⟨hr,hc⟩ => (rank_eq_add_iff_of_rowSpace_eq_sup (rowSpace_add hc)).mpr hr⟩

end OAI.NumberTheory.BSD.RADCOM.QMat
