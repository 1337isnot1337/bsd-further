/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open Square Classical

namespace Four
variable {K S : Type} [Field K] [NumberField K] [Fintype S] [DecidableEq S]

def Dot (A : Matrix S S K) := Integral A ∧ rowHt A ≤ 0

omit [DecidableEq S] in
theorem Dot.neg {A : Matrix S S K} (a : Dot A) : Dot (-A) := ⟨a.1.neg, by rw [rowHt_neg]; exact a.2⟩

theorem dot_one : Dot (1 : Matrix S S K) := ⟨integral_one, rowHt_one.le⟩

theorem gate
    (P D E X : Matrix S S K)
    (p : Integral P) (d : Dot D) (e : Dot E) (x : Dot X) (unit : X * X = 1) (off : E * X * D = 0)
    : let M := D * P * E + X
      Integral M ∧ rowHt M ≤ rowHt P + 1 ∧ ∃ B, Integral B ∧ B * M = 1 := by
  have v : Integral (D * P * E) := (d.1.mul p).mul e.1
  -- Multiplication by X turns the gate into 1 + N with N² = 0.
  let N := X * (D * P * E)
  have square : N * N = 0 := by
    calc
      N * N = (X * D * P) * (E * X * D) * (P * E) := by simp [N, mul_assoc]
      _ = 0 := by simp [off]
  refine ⟨v.add x.1, (rowHt_add ..).trans (add_le_add_left (max_le ?_ ?_) _),
    (1 - N) * X, ?_, ?_⟩
  · linarith [rowHt_mul D P, rowHt_mul (D * P) E, d.2, e.2]
  · exact x.2.trans (rowHt_nonneg _)
  · rw [sub_eq_add_neg]
    exact (integral_one.add (x.1.mul v).neg).mul x.1
  · have normalize : X * (D * P * E + X) = 1 + N := by
      rw [mul_add, unit, add_comm]
    rw [mul_assoc, normalize, ← (Commute.one_left N).mul_self_sub_mul_self_eq',
      square, sub_zero, one_mul]

omit [DecidableEq S] in
private theorem Dot.reindex {T : Type} [Fintype T] (e : T ≃ S) {A : Matrix T T K}
    (h : Dot A) : Dot (Matrix.reindexRingEquiv K e A) := by
  refine ⟨fun i j => h.1 (e.symm i) (e.symm j), rowHt_le.mpr ⟨le_rfl, ?_⟩⟩
  intro σ i
  exact (e.symm.sum_comp (fun j => ‖σ (A (e.symm i) j)‖)).le.trans
    ((rowHt_le.mp h.2).2 σ (e.symm i))

open Matrix in
theorem halves (he : Even (Nat.card S))
    : ∃ D E X : Matrix S S K,
      Dot D ∧ Dot E ∧ Dot X ∧ D + E = 1 ∧ X * X = 1 ∧ D * E = 0 ∧ E * D = 0 ∧ D * X * D = 0
        ∧ E * X * E = 0 := by
  obtain ⟨m, hm⟩ := he
  rw [Nat.card_eq_fintype_card] at hm
  let e : (Fin m ⊕ Fin m) ≃ S := Fintype.equivOfCardEq (by simp [hm])
  let R := reindexRingEquiv K e
  -- D and E project onto the two summands. X exchanges them.
  let I : Matrix (Fin m) (Fin m) K := 1
  let Z : Matrix (Fin m) (Fin m) K := 0
  let D := fromBlocks I Z Z Z
  let E := fromBlocks Z Z Z I
  let X := fromBlocks Z I I Z
  have dots : Dot D ∧ Dot E ∧ Dot X := by
    simp [Dot, D, E, X, I, Z, Integral, rowHt_le, Fintype.sum_sum_type,
      one_apply, apply_ite, isIntegral_one, isIntegral_zero]
  obtain ⟨d, f, x⟩ := dots
  refine ⟨R D, R E, R X, d.reindex e, f.reindex e, x.reindex e, ?_⟩
  simp only [← map_add R, ← map_mul R]
  simp [D, E, X, I, Z, fromBlocks_add, fromBlocks_multiply]

theorem four (he : Even (Nat.card S)) (P : Matrix S S K) (p : Integral P)
    : let good := fun M : Matrix S S K =>
        Integral M ∧ rowHt M ≤ rowHt P + 1 ∧ ∃ B, Integral B ∧ B * M = 1
      ∃ a b c d, good a ∧ good b ∧ good c ∧ good d ∧ P = (a + b) + (c + d) := by
  obtain ⟨D, E, X, d, e, x, one, xx, de, ed, ds, es⟩ := halves (K := K) he
  -- Add opposite swaps to the diagonal blocks and opposite identities to the other two.
  refine ⟨
    _,
    _,
    _,
    _,
    gate P D D X p d d x xx ds,
    gate P E E (-X) p e e x.neg (by simp [xx]) (by simp [es]),
    gate P D E 1 p d e dot_one (by simp) (by simp [ed]),
    gate P E D (-1) p e d dot_one.neg (by simp) (by simp [de]),
    ?_
  ⟩
  calc
    P = (D + E) * P * (D + E) := by rw [one, one_mul, mul_one]
    _ = _ := by
      rw [add_mul, add_mul, mul_add, mul_add]
      abel

end Four

end OAI.NumberTheory.RankCircuits.VF.Forge
