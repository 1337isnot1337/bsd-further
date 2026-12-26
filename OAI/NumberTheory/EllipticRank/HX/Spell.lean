/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.HX.DescPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {X Y Z : C.Obj} {A B : I → C.Obj} {f : X ⟶ₕ Y}

/-- A wire spelling of a given morphism. -/
abbrev Spell (f : X ⟶ₕ Y) :=
  {u : kx.Arr X.wire Y.wire // ∃ h : Descends X Y u, h.hom = f}

namespace Spell

theorem desc (p : Spell f) : Descends X Y p.val := p.prop.choose
theorem hom (p : Spell f) : p.desc.hom = f := p.prop.choose_spec

@[legal_def 3] def ofDesc {u} (h : Descends X Y u) : Spell h.hom :=
  ⟨u,h,rfl⟩

@[legal_def 3] def id (X : C.Obj) : Spell (Hom.id X) := ofDesc (Descends.id X)
def zero (X Y : C.Obj) : Spell (0 : X ⟶ₕ Y) := ofDesc (Descends.zero X Y)
@[legal_def 3] def fst (X Y : C.Obj) : Spell (Hom.fst X Y) := ofDesc (Descends.fst X Y)
@[legal_def 3] def snd (X Y : C.Obj) : Spell (Hom.snd X Y) := ofDesc (Descends.snd X Y)

@[legal_def 3] def move {g : X ⟶ₕ Y} (p : Spell f) (h : f = g) : Spell g :=
  ⟨p.val,p.desc,p.hom.trans h⟩

@[legal_def 3] def comp {g : Y ⟶ₕ Z} (q : Spell g) (p : Spell f) : Spell (g.comp f) :=
  ⟨_,q.desc.comp p.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

@[legal_def 3] def pair {g : X ⟶ₕ Z} (p : Spell f) (q : Spell g) : Spell (f.pair g) :=
  ⟨_,p.desc.pair q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    · induction x using Obj.El.ind; simp
    · induction x using Obj.El.ind; simp⟩

@[legal_def 3] def add {g : X ⟶ₕ Y} (p : Spell f) (q : Spell g) : Spell (f + g) :=
  ⟨_,p.desc.add q.desc,by
    conv_rhs => rw [←p.hom,←q.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

@[legal_def 3] def neg (p : Spell f) : Spell (-f) :=
  ⟨_,p.desc.neg,by
    conv_rhs => rw [←p.hom]
    ext x
    induction x using Obj.El.ind; simp⟩

variable [G.Small I]

@[legal_def 3] def pi {v : ∀ i, X ⟶ₕ A i} (p : ∀ i, Spell (v i))
    (hA : Legal A := by legal) (hp : Legal p := by legal) : Spell (Hom.pi v) :=
  ⟨_,Descends.tuple (fun i => (p i).desc),by
    rw [Descends.hom_tuple (fun i => (p i).desc)]
    simp only [hom]⟩

def block {v : ∀ i, A i ⟶ₕ B i} (p : ∀ i, Spell (v i))
    (hA : Legal A := by legal) (hB : Legal B := by legal)
    (hp : Legal p := by legal) : Spell (Hom.block v) :=
  ⟨_,Descends.block (fun i => (p i).desc),by
    rw [Descends.hom_block (fun i => (p i).desc)]
    simp only [hom]⟩

@[legal_def 3] def eval (A : I → C.Obj) (i : I) : Spell (Hom.eval A i) := ofDesc (Descends.eval A i)

def single (A : I → C.Obj) (i : I) (hA : Legal A := by legal) :
    Spell (Hom.single A i) :=
  (ofDesc (Descends.single A i)).move (Descends.hom_single hA)

@[legal_def 3] def codiag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) : Spell (Hom.codiag I X) :=
  ofDesc (Descends.codiag I X)
