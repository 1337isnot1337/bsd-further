/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Represent
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Total

/-!
# Fills and extensions exist

* A raw left exact module fills to a left exact module on all widths, and
  the upper closure retains exactness.
* A homomorphism given on a cofinal set extends into a left exact module.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

variable {T : Tower} [T.Laws] {C : Sheet} {F : Pen T C} {u d : HMat ℕ} {s t : T.A}

/-- Fill to a lex module; upper closure retains exactness. -/
theorem Proof.extension [C.Reg] (hf : F.RawLex)
    : ∃ G : Pen T C,
      G.supp = F.supp ∧ G.dom = all F.supp ∧ G.EqOn F F.dom ∧ G.Lex
        ∧ (F.RawEx → (G.over (hull F.supp F.dom)).Ex) := by
  obtain ⟨G, hs, hd, e, hg⟩ := Proof.extension_lex hf
  exact ⟨G, hs, hd, e, hg, fun h => Proof.extension_ex h hs hd e hg⟩

lemma HomOn.extend {F G : Pen T C} {a : HMat ℕ → C.Arr} {D : Set (HMat ℕ)}
    (ha : F.HomOn G a D) (hF : F.Act) (hG : G.Lex)
    (hD : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Hom G (F.extend G a D) ∧ Set.EqOn (F.extend G a D) a D := by
  have h := Proof.hom hF hG ha hD hc
  rw [Pen.extend, dite_eq_left h]
  exact h.choose_spec

section
variable [C.Reg]

lemma RawLex.fills [C.Reg] {F : Pen T C} (h : F.RawLex) : F.fill.Fills F := by
  obtain ⟨G, hS, hD, hEq, hL, hE⟩ := Proof.extension h
  have ex : ∃ G, Fills G F := ⟨G, { hEq, hL with supp := hS, dom := hD, ex := hE }⟩
  have eq : F.fill = ex.choose := by
    unfold fill
    rw [dite_eq_left ex]
    exact (show ∀ X : Pen T C, X.Fills F →
      { X with supp := F.supp, dom := all F.supp } = X from fun X hX => by
        rw [← hX.dom, ← hX.supp]) ex.choose ex.choose_spec
  exact eq.symm ▸ ex.choose_spec

theorem RawLex.fill_lex (h : F.RawLex) : F.fill.Lex := h.fills.toLex

theorem RawLex.fill_eqOn (h : F.RawLex) : F.fill.EqOn F F.dom := h.fills.toEqOn

theorem RawLex.up_lex (h : F.RawLex) : F.up.Lex :=
  h.fill_lex.over h.toGrid.hull.subset_all h.toGrid.hull

theorem RawEx.up_ex (h : F.RawEx) : F.up.Ex := h.rawLex.fills.ex h

theorem RawLex.up_eqOn (h : F.RawLex) : F.up.EqOn F F.dom := (F.fill.eqOn_over _).trans h.fill_eqOn

theorem RawEx.ex (h : F.RawEx) (hd : Domain F.supp F.dom) : F.Ex :=
  h.rawLex.up_eqOn.symm.ex h.up_ex (Finset.Subset.refl _) h.subset_up hd

theorem RawLex.lexAt
    (h : F.RawLex) (hu : u ∈ F.dom) (hv : u + d ∈ F.dom) (hw : u + d + d ∈ F.dom)
    (hon : d.On F.supp) (hs : d.Step) (hp : T.Pencil d s t)
    : F.LexAt u d s t :=
  (h.up_eqOn.lexAt hu hv hw hp).mp (h.up_lex.lexAt (h.subset_up hu) hon hs hp)

theorem RawEx.exAt
    (h : F.RawEx) (hu : u ∈ F.dom) (hv : u + d ∈ F.dom) (hw : u + d + d ∈ F.dom) (hon : d.On F.supp)
    (hs : d.Step) (hp : T.Pencil d s t)
    : F.ExAt u d s t :=
  (h.rawLex.up_eqOn.exAt hu hv hw hp).mp (h.up_ex.exAt (h.subset_up hu) hon hs hp)

end

end OAI.NumberTheory.BSD.RADCOM.Pen
