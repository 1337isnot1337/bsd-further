/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Power
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology Classical

/-! ## Literal arrays -/

abbrev Block (D : ℕ) := Fin (D ^ 2)

/-- Rows in the literal power. -/
@[instance_reducible]
def Word : (n D : ℕ) → Type
  | 0, _ => Unit
  | n+1, D => Block D × Word n D

instance wordFin : (n D : ℕ) → Fintype (Word n D)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | n+1, D =>
    let := wordFin n D
    inferInstanceAs (Fintype (Block D × Word n D))

abbrev Ix (I : Slots) (n D : ℕ) := I × Word n D

/-- Concatenating literal coordinates. -/
def zip : (n m k : ℕ) → n + m = k → (D : ℕ) →
    Word n D × Word m D ≃ Word k D
  | 0, m, k, h, D =>
    (show m = k from Nat.zero_add m ▸ h) ▸ Equiv.punitProd (Word m D)
  | _+1, _, 0, _, _ => by omega
  | n+1, m, k+1, _, D =>
    (Equiv.prodAssoc (Block D) (Word n D) (Word m D)).trans
      (Equiv.prodCongr (Equiv.refl _) (zip n m k (by omega) D))

def twist (n m k : ℕ) (h : n + m = k) (D : ℕ) : Equiv.Perm (Word k D) :=
  (zip n m k h D).symm.trans ((Equiv.prodComm ..).trans (zip m n k (by omega) D))

/-- Matrix with support from a chosen subset of slots to the complement.
Strictly global bounds are OK: data given with eventual bounds can always
be truncated, and used on a filter-large set. -/
structure Code (K : Type) [Field K] (I : Slots) (n : ℕ) where
  src : I → Bool
  mat (D : ℕ) : Matrix (Ix I n D) (Ix I n D) K
  support (D i j) : mat D i j ≠ 0 → src i.1 = false ∧ src j.1 = true
  integral (D i j) : IsIntegral ℤ (mat D i j)
  fee : ℝ
  nonneg : 0 ≤ fee
  bound (D i j) (σ : K →+* ℂ) : ‖σ (mat D i j)‖ ≤ Real.exp ((D : ℝ)^2 * fee)

variable {K : Type} [Field K]

namespace Code
variable {I J L : Slots} {n : ℕ}

/-- Matrix of equations for the graph. -/
def eqns (c : Code K I n) (D : ℕ) : Matrix (Ix I n D) (Ix I n D) K :=
  Matrix.diagonal (fun i => if c.src i.1 then 0 else 1) - c.mat D

/-- Literal graph. -/
def literal (c : Code K I n) (D : ℕ) : Submodule K (Ix I n D → K) :=
  LinearMap.ker (c.eqns D).mulVecLin

def overlap (c c' : Code K I n) (D : ℕ) : ℝ :=
  (Module.finrank K ↥(c.literal D ⊓ c'.literal D) : ℝ) / Fintype.card (Ix I n D)

def mass (c : Code K I n) : ℝ :=
  (Fintype.card {i // c.src i} : ℝ) / Fintype.card I

def price (c : Code K I n) (r : ℝ) : ℝ := c.mass * (c.fee / r)

/-- Literal block sum condition. -/
structure Sum (e : (J × I) ≃ L) (c : J → Code K I n) (u : Code K L n) : Prop where
  src (j i) : u.src (e (j,i)) = (c j).src i
  mat (D j i x j' i' y) :
    u.mat D (e (j,i), x) (e (j',i'), y) =
      if j = j' then (c j).mat D (i,x) (i',y) else 0

structure Cyl (n m k : ℕ) (h : n + m = k)
    (c : Code K I n) (u : Code K I k) : Prop where
  src : u.src = c.src
  mat (D i x y i' x' y') :
    u.mat D (i, zip n m k h D (x,y)) (i', zip n m k h D (x',y')) =
      if y = y' then c.mat D (i,x) (i',x') else 0

structure Swap (n m k : ℕ) (h : n + m = k) (u : Code K .two k) : Prop where
  src : u.src = Bool.not
  mat (D x y) : u.mat D (true,y) (false,x) = if y = twist n m k h D x then 1 else 0

def Close (v : K → ℝ) (d : ℝ) (c c' : Code K I n) : Prop :=
  c.src = c'.src ∧
  ∀ᶠ D in divFilter, ∀ i j,
    v (c.mat D i j - c'.mat D i j) ≤ Real.exp ((D : ℝ)^2 * (-d))

end Code

/-! ## Graph arrays on a web -/

def dualShear : Slots.two.GLQ where
  toFun x
    | false => x false - x true
    | true => x true
  invFun x
    | false => x false + x true
    | true => x true
  left_inv x := by funext b; cases b <;> simp
  right_inv x := by funext b; cases b <;> simp
  map_add' x y := by funext b; cases b <;> simp; ring
  map_smul' c x := by funext b; cases b <;> simp [mul_sub]

/-! ## Power-register packages -/

variable {F : Frame}

structure Powers (F : Frame) where
  obj : ℕ → F
  glue (n m k : ℕ) : n + m = k → obj n ▣ obj m ⟶ᵍ obj k

theorem powers_eq (p q : Powers F) (e : p.obj = q.obj)
    (h : ∀ n m k h, p.glue n m k h ≍ q.glue n m k h) : p = q := by
  cases p; cases q; cases e
  congr
  funext n m k t
  exact eq_of_heq (h n m k t)

abbrev usual (A : F) : Powers F := ⟨powReg A, powGlue A⟩

theorem zero_heq {M M' : F} (e : M = M') :
    (F.swap F.unit M ≫ᵍ F.unitor _) ≍ (F.swap F.unit M' ≫ᵍ F.unitor _) := by
  cases e; rfl

theorem succ_heq (A : F) {N N' M M' T T' : F}
    {g : N ▣ M ⟶ᵍ T} {g' : N' ▣ M' ⟶ᵍ T'}
    (e : N = N') (e' : M = M') (e'' : T = T') (h : g ≍ g') :
    (F.assoc A N M ≫ᵍ F.id A ⊠ᵍ g) ≍ (F.assoc A N' M' ≫ᵍ F.id A ⊠ᵍ g') := by
  cases e; cases e'; cases e''; cases eq_of_heq h; rfl

theorem Powers.eq_usual (p : Powers F) (A : F)
    (o : p.obj 0 = F.unit)
    (s : ∀ n, p.obj (n+1) = A ▣ p.obj n)
    (z : ∀ m, p.glue 0 m m (Nat.zero_add m) ≍
      (F.swap F.unit (p.obj m) ≫ᵍ F.unitor _))
    (g : ∀ n m k h, p.glue (n+1) m (k+1) h ≍
      (F.assoc A (p.obj n) (p.obj m) ≫ᵍ F.id A ⊠ᵍ p.glue n m k (by omega))) :
    p = usual A := by
  have e (n) : p.obj n = powReg A n := by
    induction n with
    | zero => exact o
    | succ n ih => exact (s n).trans (congrArg _ ih)
  refine powers_eq _ _ (funext e) ?_
  intro n m
  induction n with
  | zero =>
    intro k h
    obtain rfl : m = k := by omega
    exact (z m).trans (zero_heq (e m))
  | succ n ih =>
    rintro (_|k) h
    · omega
    · exact (g n m k h).trans (succ_heq _ (e n) (e m) (e k) (ih k (by omega)))

variable [Copies F]

namespace General

abbrev reg (A : Powers F) (I : Slots) (n : ℕ) := F.copy I ▣ A.obj n

def sumGate (A : Powers F) (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) :
    F.copy J ▣ reg A I n ⟶ᵍ reg A L n :=
  ((F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse J I ⊠ᵍ F.id _) ≫ᵍ F.perm (J.prod I) L e ⊠ᵍ F.id _

def cylGate (A : Powers F) (I : Slots) (n m k : ℕ) (h : n + m = k) :
    reg A I n ▣ A.obj m ⟶ᵍ reg A I k :=
  F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ A.glue n m k h

def swapGate (A : Powers F) (n m k : ℕ) (h : n + m = k) :
    reg A .two k ⟶ᵍ reg A .two k :=
  F.ctrl .two fun
    | false => F.id _
    | true => (A.glue n m k h)⁻¹ᵍ ≫ᵍ F.swap _ _ ≫ᵍ A.glue m n k (by omega)

/-- A graph family in the web, on a power package `A`. -/
abbrev Plots (K : Type) [Field K] (W : Web F) (A : Powers F) :=
  ∀ {I n}, Code K I n → W (reg A I n)

/-- Equational laws at a fixed time (indicator shape and covariance).
All laws are probability-normalized. -/
structure Laws {W : Web F} [Lat W] [BlockData W] {A : Powers F}
    (t : ℝ) (g : Plots K W A) : Prop where
  range {I n} (c : Code K I n) : anchor (-t) ≤ g c ∧ g c ≤ 0
  shape {I n} (c : Code K I n) : size (g c)^2 = -t * len (g c)

  axes {I n} (c : Code K I n) : (∀ D, c.mat D = 0) →
    g c = stack I (fun i => if c.src i then anchor (-t) else 0)
  sum (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) (c : J → Code K I n) (u : Code K L n) :
    Code.Sum e c u → g u = sumGate A J I L n e ▷ᵍ stack J (fun j => g (c j))
  cyl (I n m k) (h : n + m = k) (c : Code K I n) (u : Code K I k) :
    Code.Cyl n m k h c u → g u = cylGate A I n m k h ▷ᵍ (g c ⊗ᵍ 0)
  swap (n m k) (h : n + m = k) (u : Code K .two k) :
    Code.Swap n m k h u →
      g u = swapGate A n m k h ▷ᵍ mix .two dualShear (anchor (-t) ⊕ᵍ 0)

end General

abbrev reg (A : F) (I : Slots) (n : ℕ) := General.reg (usual A) I n

abbrev sumGate (A : F) (J I L : Slots) (n : ℕ) (e : (J × I) ≃ L) :=
  General.sumGate (usual A) J I L n e

abbrev cylGate (A : F) (I : Slots) (n m k : ℕ) (h : n + m = k) :=
  General.cylGate (usual A) I n m k h

abbrev swapGate (A : F) (n m k : ℕ) (h : n + m = k) :=
  General.swapGate (usual A) n m k h

/-- A graph family in the web, on powers of A. -/
abbrev Plots (K : Type) [Field K] (W : Web F) (A : F) :=
  General.Plots K W (usual A)

/-- Equational laws at a fixed time (indicator shape and covariance).
All laws are probability-normalized. -/
abbrev Laws {W : Web F} [Lat W] [BlockData W] {A : F}
    (t : ℝ) (g : Plots K W A) : Prop :=
  General.Laws t @g

/-! ## Stage -/

variable {P : Type} {ν : P → ℝ}

namespace General

/-- Witness on a stage, at scale r, on a power package `A`. -/
structure Witness (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop)
    (S : Stage ν) (r : ℝ) (A : Powers S.F) where
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  g : Plots K S.X A
  bound {I n} (c : Code K I n) : S.h (g c) ≤ ↑(c.price r)
  laws : Laws 1 g
  rank {I n} (c c' : Code K I n) :
    Tendsto (c.overlap c') U (𝓝 (-len (g c ⊔ g c')))
  spec (p : P) {I n} (c c' : Code K I n) (d t : ℝ) :
    active p → Code.Close (v p) d c c' → 0 < t → r * t < d →
    S.R p (dil t (g c)) = S.R p (dil t (g c'))

end General

/-- Witness on a stage, at scale r. -/
structure Witness (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop)
    (S : Stage ν) (r : ℝ) where
  A : S.F
  general : General.Witness K v active S r (usual A)

def General.Witness.witness {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}
    {A : S.F} (w : General.Witness K v active S r (usual A)) :
    Graph.Witness K v active S r :=
  ⟨A, w⟩

namespace Witness
variable {v : P → K → ℝ} {active : P → Prop} {S : Stage ν} {r : ℝ}

abbrev U (w : Witness K v active S r) := w.general.U
abbrev fine (w : Witness K v active S r) := w.general.fine
abbrev g (w : Witness K v active S r) {I n} := w.general.g (I := I) (n := n)
abbrev bound (w : Witness K v active S r) {I n} := w.general.bound (I := I) (n := n)
abbrev laws (w : Witness K v active S r) := w.general.laws
abbrev rank (w : Witness K v active S r) {I n} := w.general.rank (I := I) (n := n)
abbrev spec (w : Witness K v active S r) := w.general.spec

end Witness

/-- Availability of global graphs at all positive scales. -/
def Has (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop) (S : Stage ν) : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (Witness K v active S r)

/-! ## Samples -/

open C02

variable {σ : Type*} {S : Signals F}

namespace General

/-- Sample witness in final units, on a power package `A`. All places active. -/
structure Sample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) (r : ℝ) (A : Powers F) where
  U : Ultrafilter ℕ
  fine : (U : Filter ℕ) ≤ divFilter
  signal {I n} : Code K I n → S.Var (reg A I n)
  bound {I n} (c : Code K I n) : S.cost (signal c) ≤ c.price r
  laws (a : σ) (t : ℝ) : 0 < t →
    Laws t (fun c => (room a).play (signal c) t)
  rank {I n} (c c' : Code K I n) :
    ∃ x B : ℝ, Tendsto (c.overlap c') U (𝓝 x) ∧
      ∀ (a : σ) (t : ℝ), 0 < t →
        |len ((room a).play (signal c) t ⊔ (room a).play (signal c') t) + t * x| ≤ B
  spec (a : σ) {I n} (c c' : Code K I n) (d t : ℝ) :
    Code.Close (v (place a)) d c c' → 0 < t → r * t < d →
    (room a).play (signal c) t = (room a).play (signal c') t

end General

/-- Sample witness in final units. All places active. -/
structure Sample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) (r : ℝ) where
  A : F
  general : General.Sample K v place room r (usual A)

namespace Sample
variable {v : P → K → ℝ} {place : σ → P} {room : σ → Room S} {r : ℝ}

abbrev U (s : Sample K v place room r) := s.general.U
abbrev fine (s : Sample K v place room r) := s.general.fine
abbrev signal (s : Sample K v place room r) {I n} := s.general.signal (I := I) (n := n)
abbrev bound (s : Sample K v place room r) {I n} := s.general.bound (I := I) (n := n)
abbrev laws (s : Sample K v place room r) := s.general.laws
abbrev rank (s : Sample K v place room r) {I n} := s.general.rank (I := I) (n := n)
abbrev spec (s : Sample K v place room r) := s.general.spec

end Sample

def HasSample (K : Type) [Field K] (v : P → K → ℝ) (place : σ → P)
    (room : σ → Room S) : Prop :=
  ∀ r : ℝ, 0 < r → Nonempty (Sample K v place room r)

end OAI.NumberTheory.BSD.RADCOM.Graph
