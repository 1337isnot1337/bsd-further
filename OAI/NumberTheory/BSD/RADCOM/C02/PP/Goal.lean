/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Tile
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Word
public import OAI.NumberTheory.BSD.RADCOM.C02.RowsFrame
public import OAI.NumberTheory.BSD.RADCOM.C02.MarkWindow
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Match

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PP

open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Mark Layout Filter

variable {ι : Type 1} {τ : Type}
variable {X : Tile ι τ}

/-! ## Slots -/

abbrev arrayRows (I : Slots) (A : Rows ι) : Rows ι :=
  (Rows.copy ι I).prod A

def Mat.slot (I : Slots) (j : I) {A : Rows ι} : Mat A (arrayRows I A) :=
  .send fun _ a => (j,a)

open scoped Classical in
/-- Matrix of a slot operation (on the slots alone). -/
def coeff (I : Slots) (g : I.GLQ) : Matrix I I ℚ :=
  Matrix.of fun i j => g (Pi.single j 1) i

theorem coeff_apply (I : Slots) (g : I.GLQ) [d : DecidableEq I] (i j) :
    coeff I g i j = g (Pi.single j 1) i := by
  cases Subsingleton.elim d (Classical.typeDecidableEq I)
  rfl

def Mat.mix (I : Slots) (g : I.GLQ) {A : Rows ι} : Mat (arrayRows I A) (arrayRows I A) :=
  Mat.const ι (coeff I g) ⊡ Mat.id

def Tile.stack (X : Tile ι τ) (I : Slots) {A L} (x : I → X A L) : X (arrayRows I A) L :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => X.push (.slot I j) (x j))

def Tile.mix (X : Tile ι τ) (I : Slots) (g : I.GLQ) {A L} (x : X (arrayRows I A) L) :=
  X.push (.mix I g) x

/-! ## Frame and realization -/

variable [Nonempty ι]

abbrev realm (ι : Type 1) [Nonempty ι] (τ : Type) : Frame :=
  Mark.frame (Rows.frame ι) τ

abbrev row (A : Rows ι) (L : Layout τ) : realm ι τ := (A, L)

abbrev changeGate {A B : Rows ι} {L M : Layout τ} (g : A.Gate B) (r : L.Hom M) :
    row A L ⟶ᵍ row B M := (g,r)

abbrev Realizer (X : Tile ι τ) (W : Web (realm ι τ)) :=
  ∀ ⦃A L⦄, X A L → W (row A L)

variable (E : Env X)
variable {W : Web (realm ι τ)}

/-- In a balanced sum, testing a generator against a shifted origin on the first block
suffices to determine the tensor probe. -/
def Graded [Lat W] (pt : Realizer X W) : Prop :=
  ∀ ⦃Z⦄ (v : W Z),
    (∀ ⦃A B L⦄, Bal A B → ∀ ⦃z : X (A.sum B) L⦄, E.Gen z →
      Moment.Test v (pt z) (fun t => pt (X.sum (X.lift (X A L).o (-2*t)) (X B L).o))) →
    ∀ A L z, Moment.residue v (z : W (row A L)) = 0

/-- Auxiliary distance for cube comparison. -/
structure Aux (d : ∀ ⦃A L⦄, X A L → X A L → ℝ) : Prop where
  nonneg {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) : 0 ≤ d x y
  quad {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) :
    d (X.ten x x) (X.ten y y) ^ 2 + d (X.ten x y) (X.ten y x) ^ 2 ≤ 4 * d x y ^ 2
  bound : ∃ K, 0 ≤ K ∧ ∀ ⦃A L⦄ ⦃x y : X A L⦄, E.Gen x → E.Gen y →
    E.rawHalf x y ≤ (d x y + K) ^ 2 / 2

/-- Permutation control bound. -/
def Controlled (pt : Realizer X W) : Prop :=
  ∀ ⦃A B Z L M N⦄ ⦃y : X B M⦄ ⦃z : X Z N⦄, E.Gen y → E.Boost z →
    ∀ (h g : (A.prod B).Gate (A.prod B)) ⦃k⦄,
      Simulation Z (fun f => X.push (.gate f) (X.ten y z) = X.ten y z) h g k →
      ∀ x : W (row A L),
        dist (x ⊗ᵍ pt y) (changeGate g (.refl (L ++ₗ M)) ▷ᵍ (x ⊗ᵍ pt y)) ≤
        k * dist (x ⊗ᵍ pt y) (changeGate h (.refl (L ++ₗ M)) ▷ᵍ (x ⊗ᵍ pt y))

/-- If row gates act through germs already at tile level, they continue to do so. -/
def ActsThrough (X : Tile ι τ) (W : Web (realm ι τ)) : Prop :=
  ∀ (u : Filter ι) (L),
    (∀ {A B : Rows ι} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ x : X A L, X.push (.gate g) x = X.push (.gate h) x) →
    ∀ {A B : Rows ι} {M : Layout τ} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ (r : L.Hom M) (x : W (row A L)), changeGate g r ▷ᵍ x = changeGate h r ▷ᵍ x

/-- The PP realization output. The point map is only used on generators. -/
structure Works [Lat W] [LooseData W] (pt : Realizer X W) : Prop where
  window : LooseWindow W
  fuseMix : FuseMix W
  actsThrough : ActsThrough X W

  origin (A L) : pt (X A L).o = 0
  mono {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (h : x ≤ y) : pt x ≤ pt y
  lift {A L} {x : X A L} (hx : E.Gen x) (t) : pt (X.lift x t) = shift (pt x) t
  ten {A B L M} {x : X A L} {y : X B M} (hx : E.Gen x) (hy : E.Gen y) :
    pt (X.ten x y) = pt x ⊗ᵍ pt y
  gate {A B L M} (g : Rows.Gate A B) (r : Hom L M) {x : X A L} (hx : E.Gen x) :
    pt (X.rel r (X.push (.gate g) x)) = changeGate g r ▷ᵍ pt x
  gen_stack (I : Slots) {A L} (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    E.Gen (X.stack I x)
  stack (I : Slots) {A L} (x : I → X A L) (hx : ∀ j, E.Gen (x j)) :
    pt (X.stack I x) = lstk I (fun j => pt (x j))
  gen_mix (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    E.Gen (X.mix I g x)
  mix (I : Slots) {A L} (g : I.GLQ) {x : X (arrayRows I A) L} (hx : E.Gen x) :
    pt (X.mix I g x) = lmix I (A := row A L) g (pt x)

  length {A L} {x : X A L} (hx : E.Gen x) : len (pt x) = E.v x
  gap {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y) (t) :
    call (pt x) (pt y) t ≤ E.rawCall x y t

  approx {A L} {x y : X A L} (hx : E.Gen x) (hy : E.Gen y)
      {r} (hr : dist (pt x) (pt y) ^ 2 / 2 < r) :
    ∃ d, Aux E d ∧ d x y ^ 2 / 2 < r
  graded : Graded E pt
  controlled : Controlled E pt

end OAI.NumberTheory.BSD.RADCOM.PP

namespace OAI.NumberTheory.BSD.RADCOM.PP
open OAI.NumberTheory.HeckeWeil.G Mark

/-- Local PP realization theorem. -/
class Goal : Prop where
  realizes {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ} (E : Env X) [E.Laws] :
    ∃ (W : Web (realm ι τ)) (_ : Lat W) (_ : AllTight W) (_ : Loose W),
      ∃ pt : Realizer X W, Works E pt

end OAI.NumberTheory.BSD.RADCOM.PP
