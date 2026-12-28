/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkStack
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic

/-!
# Relaxation of vector-valued column charts (definitions)

`l` links upstream base objects `w i` to a downstream base object `W`.
`l.ColOver m a A e` says `m` similarly links column frames `a i` on `w i` to
column frame `A` on `W`. After reindexing by `e`, compatibility with the
column inclusions determines compatibility with the projections.

`Chart.UltraLink` says on every such column link, downstream degree is relaxed
ultralimit of upstream degrees. `Chart.ultra` chooses such downstream chart.

The chart values are from an ordered topological space. Typically, symmetric matrices
or functions valued therein.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter

variable
  {ι : Type*} [Small.{1} ι]
  {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Length]
  {D : Sheet} {F : (UP U C).Map D} {w : ∀ i, (C i).Ob} {W : D.Ob}

namespace Sheet.Map.UPLink

/-- Column link compatibility, with index equivalences given everywhere. -/
structure ColOver (l m : F.UPLink) (a : ∀ i, (w i).Col) (A : W.Col) (e : ∀ i, A.I ≃ (a i).I)
    : Prop where
  baseSrc : ∀ᶠ i in (U : Filter ι), l.src i = w i
  baseTgt : l.tgt = W
  src : ∀ᶠ i in (U : Filter ι), m.src i = (a i).total
  tgt : m.tgt = A.total
  inc (j) : l.Arr m (fun i => (a i).inc (e i j)) (A.inc j)

namespace ColOver

variable {l m : F.UPLink} {a : ∀ i, (w i).Col} {A : W.Col} {e : ∀ i, A.I ≃ (a i).I}

theorem stacked (h : l.ColOver m a A e) :
    Stacked (fun _ => l) (fun i => (a i).stack.reindex (e i)) A.stack m where
  part_src j := h.baseSrc.mono fun i hi => hi.trans ((a i).part (e i j)).symm
  part_tgt j := h.baseTgt.trans (A.part j).symm
  src := h.src
  tgt := h.tgt
  inc := h.inc

/-- The projections are determined by their composites with the column inclusions. -/
theorem pr (h : l.ColOver m a A e) (j : A.I) :
    m.Arr l (fun i => (a i).pr (e i j)) (A.pr j) :=
  h.stacked.pr j

end ColOver

/-- Compatibility, suppressing column index equivalences. -/
def Col (l m : F.UPLink) (a : ∀ i, (w i).Col) (A : W.Col) : Prop := ∃ e, l.ColOver m a A e

end Sheet.Map.UPLink

namespace Chart
variable {V : Type*} [TopologicalSpace V] [PartialOrder V] [F.PP]

structure UltraLink (l : F.UPLink) (d : ∀ i, Chart (w i).columnShell V) (c : Chart W.columnShell V)
    : Prop where
  src : ∀ᶠ i in (U : Filter ι), l.src i = w i
  tgt : l.tgt = W
  relax {m} {a : ∀ i, (w i).Col} {A : W.Col} (h : l.Col m a A)
    : Deg.VRelax U m.Cut (fun i => (d i).D (a i)) (c.D A)

end Chart
end OAI.NumberTheory.BSD.RADCOM
