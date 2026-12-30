/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Labels

/-!
# Strictification: making sums of labels

Also generic helper `solve` for choosing labels and compatible
comparisons simultaneously for payloads and roofs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.SF
open Sheet Sheet.Ob Sheet.Arr

namespace Label
variable {W : Coh} [Std W]

/-- Solve a request, also with the matched comparison on the roof
if it was needed. -/
theorem solve (m n : W.η.Link) (p : W.C.Arr)
    (t : p :ₒ n.src ⟶ m.src) (e : p.Epi) (b : W.Bundle n.src) :
    ∃ x : Label W, ∃ f, Comp x.l m f ∧
      (¬ W.Bundle x.l.src → ∀ (z : Label W) g, Comp z.l n g →
        x.top = z ∧ f ⊚ x.p = p ⊚ g) := by
  obtain ⟨z,g,h⟩ := exists_bundle n b
  have tg := h.on
  have ig := h.iso
  obtain ⟨x,f,hf,s⟩ := rename m z (p ⊚ g) (by wt) (h.bundle.mpr b) (by wt)
  refine ⟨x, f, hf, fun nb z' g' h' => ?_⟩
  obtain ⟨rfl,rfl⟩ := comp_unique h h' (fun nh => (nh b).elim)
  exact s (hf.bundle.not.mp nb)

instance : Zero (Label W) := ⟨(exists_label (W := W) 0).choose⟩

theorem cmp_zero : ∃ f, Comp (0 : Label W).l 0 f :=
  (exists_label _).choose_spec


/-- Label and comparison satisfying matching roof requirement. -/
structure Solution (m n : W.η.Link) (p : W.C.Arr) where
  x : Label W
  f : W.C.Arr
  cmp : Comp x.l m f
  roof : ¬ W.Bundle x.l.src → ∀ (z : Label W) g, Comp z.l n g →
      x.top = z ∧ f ⊚ x.p = p ⊚ g

def solution (m n : W.η.Link) (p : W.C.Arr)
    (t : p :ₒ n.src ⟶ m.src) (e : p.Epi) (b : W.Bundle n.src) :
    Solution m n p where
  x := (solve m n p t e b).choose
  f := (solve m n p t e b).choose_spec.choose
  cmp := (solve m n p t e b).choose_spec.choose_spec.1
  roof := (solve m n p t e b).choose_spec.choose_spec.2

/-- Normalization preserves the proposed roof exactly when its arrow is a
comparison whenever the target is a bundle. -/
theorem Solution.roof_iff {m n : W.η.Link} {p g : W.C.Arr}
    (s : Solution m n p) (t : p :ₒ n.src ⟶ m.src)
    {z : Label W} (h : Comp z.l n g) :
    (s.x.top = z ∧ s.f ⊚ s.x.p = p ⊚ g) ↔ (W.Bundle m.src → Comp n m p) := by
  constructor
  · rintro ⟨hz, hf⟩ b
    have bx := s.cmp.bundle.mpr b
    rw [top_eq bx] at hz
    subst z
    rw [p_eq bx, comp_id s.cmp.on.src] at hf
    have cmp := h.inv.trans s.cmp
    rw [hf, comp_assoc, h.iso.comp_inv, h.on.tgt, comp_id t.src] at cmp
    exact cmp
  · intro criterion
    by_cases b : W.Bundle m.src
    · have bx := s.cmp.bundle.mpr b
      rw [top_eq bx, p_eq bx, comp_id s.cmp.on.src]
      exact comp_unique s.cmp (h.trans (criterion b)) (fun nb => (nb b).elim)
    exact s.roof (s.cmp.bundle.not.mpr b) z g h

variable (x y : Label W)

def addSolution :
    Solution (x.l ⊞ y.l) (x.top.l ⊞ y.top.l) (x.p ⊞ y.p) :=
  solution _ _ _ (by wt) (x.epi.plus y.epi) <| by
    rw [Map.Link.src_plus, Std.plus]
    exact ⟨x.bundle_top,y.bundle_top⟩

instance : HasPlus (Label W) := ⟨fun x y => (addSolution x y).x⟩

def addator := (addSolution x y).f

theorem cmp_addator : Comp (x ⊞ y).l (x.l ⊞ y.l) (addator x y) :=
  (addSolution x y).cmp


@[wt] theorem src_addator : (addator x y).src = (x ⊞ y).l.src :=
  (cmp_addator x y).on.src
@[wt] theorem tgt_addator : (addator x y).tgt = x.l.src ⊞ y.l.src :=
  ((cmp_addator x y).on.tgt).trans (Map.Link.src_plus ..)
@[wt] theorem iso_addator : (addator x y).Iso := (cmp_addator x y).iso

theorem roof_add :
    (x ⊞ y).top = x.top ⊞ y.top ∧
    addator x y ⊚ (x ⊞ y).p = (x.p ⊞ y.p) ⊚ addator x.top y.top := by
  apply ((addSolution x y).roof_iff (by wt) (cmp_addator x.top y.top)).mpr
  intro b
  rw [Map.Link.src_plus, Std.plus] at b
  obtain ⟨hx, hy⟩ := b
  rw [top_eq hx, top_eq hy, p_eq hx, p_eq hy, id_plus_id]
  exact Comp.refl _

end Label
end OAI.NumberTheory.BSD.RADCOM.Coh.SF
