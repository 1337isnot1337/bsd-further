/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

/--
A covering column of sections in the sense used for lex
modules. Universally on such modules, the column is jointly
monic, and has image given by the Koszul equations `cᵢ yⱼ = cⱼ yᵢ`.
-/
structure Cover (T : Tower) (S : Finset ℕ) (d : HMat ℕ) {ι : Type} (c : ι → T.A) : Prop where
  width : d.Width S
  nonneg : 0 ≤ d
  mem (i) : c i ∈ T.H d
  inj {C : Sheet} {F : Pen T C} {u v}
    : F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d
      → ∀ x, x ∈ (F.obj u).full → (∀ i, F.map u v (c i) x = 0) → x = 0
  lift {C : Sheet} {F : Pen T C} {u v}
    : F.Lex → S ⊆ F.supp → u ∈ F.dom → v - u = d
      → ∀ y : ι → C.El,
        (∀ i, y i ∈ (F.obj v).full)
          → (∀ i j, F.map v (v + d) (c i) (y j) = F.map v (v + d) (c j) (y i))
          → ∃ x ∈ (F.obj u).full, ∀ i, F.map u v (c i) x = y i

/-! Chosen operations. Use API rather than unfolding. -/

variable {T : Tower} {C : Sheet}

/-- Predicate for extending a raw pencil module. -/
structure Fills (G F : Pen T C) : Prop extends G.EqOn F F.dom, G.Lex where
  supp : G.supp = F.supp
  dom : G.dom = all F.supp
  ex : F.RawEx → (G.over (hull F.supp F.dom)).Ex

open scoped Classical in
/-- Completion to all widths. -/
def fill (F : Pen T C) : Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := all F.supp }

/-- Completion to upper closure. Preferred if starting with a `RawEx`. -/
def up (F : Pen T C) : Pen T C := F.fill.over (hull F.supp F.dom)

@[simp]
theorem fill_supp (F : Pen T C) : F.fill.supp = F.supp := rfl
@[simp]
theorem fill_dom (F : Pen T C) : F.fill.dom = all F.supp := rfl

open scoped Classical in
/-- A chosen homomorphism extending `a` on `D` if possible. -/
def extend (F G : Pen T C) (a : HMat ℕ → C.Arr) (D : Set (HMat ℕ)) : HMat ℕ → C.Arr :=
  if h : ∃ b, F.Hom G b ∧ Set.EqOn b a D then h.choose else a

end OAI.NumberTheory.BSD.RADCOM.Pen
