/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Engine.Live
public import OAI.NumberTheory.EllipticRank.Engine.EntailSum

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {i j : Owner s} {D E : Board s}
variable {x y : Expr a} {r : Sensor a} {d : ℝˢ}

theorem le_gather {I J : NSA.Obj} (h : HFinite I) (F : I ⟶ᵢ HFinset J) (i : I) :
    F i ≤ gather F := by
  rw [gather_splice]; exact le_splice _ (HFinset.mem_univ i)

namespace Market
variable {I : NSA.Obj.{0}} [o.q.Small I]

/-- A legal family of regions indexed by an `o`-small type has a common valid
cover if each region has a valid cover. Take the union of their home boards. -/
theorem Valid.covers (F : I → Region s)
    (p : ∀ i, ∃ D, M.Valid o D ∧ F i ⊆ D.area) (legalF : Legal F := by legal) :
    ∃ D, M.Valid o D ∧ ∀ i, F i ⊆ D.area := by
  obtain ⟨homes, eq⟩ := Legal.internal (show Legal (fun i => (F i).home) by legal)
  have cover (i) : M.Valid o (homes i) ∧ F i ⊆ Board.area (homes i) := by
    rw [← congrFun eq i]
    obtain ⟨_, v, h⟩ := p i
    exact Region.spec v h
  refine ⟨_, Valid.joinAll homes (fun i => (cover i).1), ?_⟩
  intro i x hx
  exact Board.area_mono (le_gather (o.q.small_hFinite I) homes i) ((cover i).2 hx)

variable (z : I ⟶ᵢ exprs a)

theorem Live.covers (p : ∀ i, M.Live o (z i)) :
    ∃ D, M.Valid o D ∧ ∀ i, Expr.On (z i) D.area := by
  simp_rw [← Expr.footprint_sub]
  exact Valid.covers (fun i => Expr.footprint (z i)) fun i => by
    simpa only [Expr.footprint_sub] using (p i).cover

theorem Live.sum (t) (p : ∀ i, M.Live o (z i)) : M.Live o (Expr.sum t z) := by
  have := o.small I
  obtain ⟨_,v,h⟩ := Live.covers z p
  exact ⟨B.good_sum _ _ (fun i => (p i).good),_,v,Expr.on_sum _ _ (fun i _ => h i)⟩

theorem Silent.sum (t) (live : ∀ i, M.Live o (z i)) (hr : B.sense r) (md : G.Mod d)
    (p : ∀ i, M.Silent o {see r d (z i)}) : M.Silent o {see r d (Expr.sum t z)} :=
  let ⟨_,v,h⟩ := Live.covers z live
  ⟨_,v,.sum z v.ok hr md t (fun i => (p i).knows v (by simp [h]))⟩

theorem Silent.joinAll (F : I ⟶ᵢ HFinset (claims s))
    (live : ∀ i, ∃ D, M.Valid o D ∧ Guard.On (F i) D.area)
    (p : ∀ i, M.Silent o (F i)) : M.Silent o (gather F) := by
  simp_rw [← Guard.footprint_sub] at live
  obtain ⟨D, v, h⟩ := Valid.covers (fun i => Guard.footprint (F i)) live
  exact ⟨D, v, .joinAll v.ok F fun i => (p i).knows v (Guard.footprint_sub.mp (h i))⟩
