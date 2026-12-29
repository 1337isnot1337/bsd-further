/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Logic.Equiv.List
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.QField

/-! # Countability of matrices with entries in a countable field -/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

instance : Countable qRat := (Set.countable_range (fun q : ℚ => (q : ℍ))).to_subtype

variable {ι κ : Type} [Countable ι] [Countable κ] {S : Type} [SetLike S ℍ]

/-- Each finite rectangle admits only countably many tables of allowed entries.
Every matrix arises by extending such a table by zero. -/
lemma QMat.countable_of_entries {P : QMat ι κ → Prop} (K : ι → κ → Set ℍ)
    [∀ i j, Countable (K i j)] (h : ∀ A, P A → ∀ i j, A i j ∈ K i j) :
    Countable {A // P A} := by
  classical
  let extend (s : Finset ι) (t : Finset κ) (v : ∀ i : s, ∀ j : t, K i j) : Matrix ι κ ℍ :=
    Matrix.of fun i j => if h : i ∈ s ∧ j ∈ t then v ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hc := Set.countable_iUnion fun s => Set.countable_iUnion fun t =>
    Set.countable_range (extend s t)
  refine (hc.preimage QMat.toMatrix_injective).mono ?_
  intro A ha
  obtain ⟨s, t, hs⟩ := A.isFinite
  refine Set.mem_iUnion₂.mpr ⟨s, t, fun i j => ⟨_, h A ha i j⟩, ?_⟩
  ext i j : 1
  simp only [extend, Matrix.of_apply]
  split
  · rfl
  · exact (not_ne_iff.mp (mt (@hs i j) ‹_›)).symm

theorem QMat.countable_entriesIn (s : S) [Countable s]
    : {A : QMat ι κ | A.EntriesIn s}.Countable :=
  countable_of_entries (fun _ _ => s) (fun _ h => h)

theorem HMat.countable_entriesIn (s : S) [Countable s] : {A : HMat ι | A.EntriesIn s}.Countable :=
  (QMat.countable_entriesIn s).preimage mat_injective

end OAI.NumberTheory.BSD.RADCOM
