/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v
open Function

variable {I J : Obj}

/-- Jointly legal surjective parametrization on a fixed nonempty token. -/
def Covered (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ D : Probe, Nonempty D ∧ ∃ e : ∀ i, D → α i, Legal e ∧ ∀ i, Surjective (e i)

namespace Covered

variable {α : I → Type u} {β : I → Type v} {S T : Space}
variable [∀ i, Law (α i) S] [∀ i, Law (β i) T]

theorem nonempty (ha : Covered α) (i : I) : Nonempty (α i) :=
  let ⟨_,ne,e,_,_⟩ := ha
  ne.map (e i)

theorem reindex (ha : Covered α) (r : J → I) (lr : Legal r) :
    Covered (fun j => α (r j)) :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun j => e (r j),by legal,fun j => s (r j)⟩

theorem image (ha : Covered α) (f : ∀ i, α i → β i) (lf : Legal f)
    (sf : ∀ i, Surjective (f i)) : Covered β :=
  let ⟨D,ne,e,_,s⟩ := ha
  ⟨D,ne,fun i d => f i (e i d),by legal,fun i => (sf i).comp (s i)⟩

theorem internal (I J : Obj) [Testable J] (ne : Nonempty J) :
    Covered (fun _ : I => Obj.El J) := by
  obtain ⟨P,r,s,e⟩ := Testable.exists_retract (A := J)
  exact ⟨P,⟨s ne.some⟩,fun _ d => r d,by legal,fun _ j => ⟨_,e j⟩⟩

theorem of_token (D : Obj) [Testable D] (ne : Nonempty D)
    (f : ∀ i, D → α i) (lf : Legal f) (sf : ∀ i, Surjective (f i)) :
    Covered α :=
  (internal I D ne).image f lf sf

/-! ## Optimization -/

variable {G : Scale} [Testable I]

/-- Minimize on the testable token and map the minimizer through the cover.
Surjectivity lets us compare with every point of the target. -/
theorem min (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i (x i) ≤ f i y := by
  obtain ⟨D,ne,e,le,surj⟩ := ha
  obtain ⟨t,lt,ht⟩ := Legal.choose_min (J := fun _ : I => D.obj)
    (f := fun i d => f i (e i d)) (by legal) (isInternal_const (B := fixed (Type 3)) I D.obj).legal
  refine ⟨fun i => e i (t i), by legal, fun i y => ?_⟩
  obtain ⟨d,rfl⟩ := surj i y
  exact ht i d

theorem max (ha : Covered α)
    (f : ∀ i, α i → G.R) (hf : Legal f) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i y, f i y ≤ f i (x i) :=
  let ⟨x,lx,h⟩ := ha.min (fun i y => -f i y) (by legal)
  ⟨x,lx,fun i y => neg_le_neg_iff.mp (h i y)⟩

theorem zeros (ha : Covered α) (f : ∀ i, α i → G.R) (hf : Legal f)
    (ex : ∀ i, ∃ y, f i y = 0) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = 0 := by
  obtain ⟨x,lx,h⟩ := ha.min (fun i y => |f i y|) (by legal)
  refine ⟨x,lx,fun i => ?_⟩
  obtain ⟨y,hy⟩ := ex i
  simpa [hy] using h i y

end Covered

/-- Legal scalar defect detecting equality, no metric axioms needed. -/
def Detectable (G : Scale) (α : I → Type u) {S : Space} [∀ i, Law (α i) S] : Prop :=
  ∃ d : ∀ i, α i → α i → G.R, Legal d ∧ ∀ i x y, d i x y = 0 ↔ x = y

namespace Covered
variable {G : Scale}

theorem lift [Testable I] {α : I → Type u} {β : I → Type v} {S T : Space}
    [∀ i, Law (α i) S] [∀ i, Law (β i) T]
    (ha : Covered α) (db : Detectable G β)
    (f : ∀ i, α i → β i) (lf : Legal f) (z : ∀ i, β i) (lz : Legal z)
    (ex : ∀ i, ∃ y, f i y = z i) :
    ∃ x : ∀ i, α i, Legal x ∧ ∀ i, f i (x i) = z i := by
  obtain ⟨d,_,det⟩ := db
  simpa only [det] using ha.zeros (fun i y => d i (f i y) (z i)) (by legal)
    (by simpa only [det] using ex)


end Covered
end OAI.NumberTheory.RankCircuits.NSA
