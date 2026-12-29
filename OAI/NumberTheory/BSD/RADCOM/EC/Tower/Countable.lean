/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Countable
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width

/-! Countability of some graded matrix sets. -/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

instance : Countable qRatH := by
  let f (v : ℚ × ℚ × ℚ × ℚ) : ℍ := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  have h : (qRatH : Set ℍ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := mem_qRatH.mp hx
    exact ⟨(a, b, c, d), by ext <;> assumption⟩
  exact ((Set.countable_range f).mono h).to_subtype

instance : Countable qRatI :=
  Set.Countable.mono qRatI_le_qRatH (inferInstanceAs (Countable qRatH))

instance (a : Color) : Countable a.coeff := by
  cases a
  · exact inferInstanceAs (Countable qRat)
  · exact inferInstanceAs (Countable qRatI)

variable {ι κ C S : Type} [Countable ι] [Countable κ] [SetLike S ℍ]

namespace QMat

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) (d : κ → C)
    : Countable {A : QMat ι κ // A.Graded K c d} :=
  countable_of_entries (fun i _ => K (c i)) (fun _ h => h.mem)

end QMat

namespace HMat

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C)
    : Countable {A : HMat ι // A.Graded K c} :=
  Set.Countable.preimage (s := {A : QMat ι ι | A.Graded K c c})
    (inferInstanceAs (Countable {A : QMat ι ι // A.Graded K c c})) mat_injective

lemma countable_allowed : {A : HMat ℕ | A.Allowed}.Countable :=
  inferInstanceAs (Countable {A // Allowed A})

lemma countable_width (s : Finset ℕ) : {A | Width A s}.Countable :=
  countable_allowed.mono fun _ h => h.allowed

instance (s : Finset ℕ) : Countable {A // Width A s} := (countable_width s).to_subtype

end HMat
end OAI.NumberTheory.BSD.RADCOM
