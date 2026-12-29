/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open Energy MeasureTheory OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

section C11Part
variable {B : Blocks} {v : Dims B}

/-- A common set of charge coefficients works across all factors. The
flags themselves are chosen independently. The single-factor version
will be applied to a trial, the product version to the leaves of a tree. -/
def CrossBound {I : Type} [Fintype I] {L : Type*} [RankLat L]
    (d : I → Deg L (Form v)) (p q : Probe v) (e : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {f : I → ι → F L},
    (∀ i j, (d i).FinReg (f i j))
      → ∀ {a b z : ι → ℝ},
        Coeff a b z
          → let A : Side v ι := (p.sq, a)
            let D : Side v ι := (q.sq, b)
            let Z : Side v ι := (p.xy q, z)
            ((e + ∑ i, (d i).adjust 0 (f i) A D Z (p.k q) : ℝ) : EReal) ≤
              ∑ i, ((d i).side (f i) (A + D)).energy

variable {C : Sheet} [C.Length] [C.Complete] {X : C.Ob}
variable {α : Type} [MeasurableSpace α]

/-- The two diagonal functions and the cross term are square integrable.
The degree identities hold on every measurable event, with a score
bound for the diagonal sum. -/
structure CostCert (L : Label X.End α) (d : Deg C.Cut (Form v)) (p q : Probe v) (l r b : α → ℝ)
    : Prop where
  base : (d.comap (Subtype.val : Set.Iic X.full → C.Cut)).EBase
  host {U} : d.Reg U → U ≤ X.full
  sl : MemLp l 2 L.law
  sr : MemLp r 2 L.law
  sb : MemLp b 2 L.law
  left {E} (hE : MeasurableSet E) : (d.test p.sq).deg (L.cut E) = ∫ x in E, l x ∂L.law
  right {E} (hE : MeasurableSet E) : (d.test q.sq).deg (L.cut E) = ∫ x in E, r x ∂L.law
  cross {E} (hE : MeasurableSet E) : (d.test (p.xy q)).deg (L.cut E) = ∫ x in E, b x ∂L.law
  scored : L.Scored (d.test (p.sq + q.sq)) (l + r)

end C11Part

end OAI.NumberTheory.BSD.RADCOM.C11
