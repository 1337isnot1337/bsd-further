/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Tra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval
namespace Tra

section
variable {X Y : Type*} [Cone X] [Cat Y]

/-- The fee along D, t ≥ 0. -/
def fee (R : X → Y) (d x : X) (t : ℝ) : ℝ := charge R x (R (dil t d)) - t * pair x d

/-- Finite-fee condition. -/
def Lit (R : X → Y) (d x : X) : Prop := ∃ C, ∀ t : ℝ, 0 ≤ t → fee R d x t ≤ C

/-- Correction term: limiting fee on lit directions. -/
def corr (R : X → Y) (d x : X) : ℝ := limUnder atTop (fee R d x)

variable {R : X → Y} (hR : IsSolar R) (d : X)

/-- Graph extended to the closure of the projected and translated lit locus. -/
def sunGraph : Set (Tra (rad d) × Tra (hR.dir d)) :=
  closure
    {p | ∃ x s, Lit R d x ∧
      slide (proj (rad d) x) s = p.1 ∧
      slide (point (hR.dir d) (fun t => flow (hR.dir x) (R (dil t d)) 1)) s = p.2}

/-- Transverse solar map. Outside the closed projected-translated locus, zero. -/
def sun (a : Tra (rad d)) : Tra (hR.dir d) := by
  classical
  exact if h : ∃ b, (a, b) ∈ sunGraph hR d then h.choose else 0

end

end Tra

end OAI.NumberTheory.HeckeWeil.AR
