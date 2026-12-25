/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Engine.Validity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}
variable {D : Board s} {U : Region s}

open Classical

/-- For a region covered by a valid board, the smallest closed board covering it.
Each owner's parents are already closed, so one union of clusters suffices. -/
@[internal] def Region.home (U : Region s) : Board s :=
  let clusters := opack (@Owner.cluster s)
  ★(if h : (Alphabet.Store.owner '' U).Finite then h.toFinset.biUnion clusters else ∅)

theorem Region.mem_home (h : U ⊆ D.area) {j : Owner s} :
    j ∈ U.home ↔ ∃ x ∈ U, j ∈ x.owner.cluster := by
  standardize with h
  have sub : Alphabet.Store.owner '' U ⊆ (D : Set s.Owner) := Set.image_subset_iff.mpr h
  rw [dite_eq_left (D.finite_toSet.subset sub)]
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hj⟩
    exact ⟨x, hx, hj⟩
  · rintro ⟨x, hx, hj⟩
    exact ⟨x.owner, ⟨x, hx, rfl⟩, hj⟩

theorem Region.home_le (c : D.Closed) (h : U ⊆ D.area) : U.home ≤ D := by
  intro j hj
  obtain ⟨x, hx, m⟩ := (Region.mem_home h).mp hj
  exact c.sub (mem_board.mp (h hx)) m

theorem Region.spec (p : M.Valid o D) (h : U ⊆ D.area) :
    M.Valid o U.home ∧ U ⊆ U.home.area := by
  refine ⟨p.down ?_ (Region.home_le p.closed h), ?_⟩
  · intro j hj i hi
    obtain ⟨x, hx, m⟩ := (Region.mem_home h).mp hj
    have cert := p.cert (mem_board.mp (h hx))
    exact (Region.mem_home h).mpr ⟨x, hx, Owner.closed cert.closed j m hi⟩
  · intro x hx
    exact mem_board.mpr ((Region.mem_home h).mpr ⟨x, hx, x.owner.self⟩)

@[internal] def Expr.footprint (x : Expr a) : Region s :=
  ★({i | ∃ k t, x ⟨k,t,i⟩ ≠ 0})

theorem Expr.footprint_sub {x : Expr a} : x.footprint ⊆ U ↔ x.On U := by
  standardize
  constructor
  · intro h k t i n
    by_contra v; exact n (h ⟨k,t,v⟩)
  · rintro h i ⟨k,t,v⟩
    by_contra n; exact v (h k t i n)

@[internal] def Guard.footprint (g : Guard s) : Region s :=
  let areas := opack (fun c : Claim s => c.expr.footprint)
  ★(⋃ c ∈ g, areas c)

theorem Guard.footprint_sub : g.footprint ⊆ U ↔ g.On U := by
  simp_rw [Guard.On, ← Expr.footprint_sub]
  standardize
  exact Set.iUnion₂_subset_iff

@[internal] def Expr.home (x : Expr a) := x.footprint.home
@[internal] def Guard.home (g : Guard s) := g.footprint.home
