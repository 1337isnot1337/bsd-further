/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Statement
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
import OAI.NumberTheory.BSD.RADCOM.C05.EI.GradedProof
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Proof

/-!
# Mixed charges over a graded product

The factors share a label. Joining one flag per factor gives
exactly the summed comparison needed to cancel all scores.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Cost

open OAI.NumberTheory.HeckeWeil.AR Energy MeasureTheory OAI.NumberTheory.ShaFiniteness

noncomputable section

variable {B : Blocks} {v : Dims B}
variable {I : Type} [Fintype I]

private abbrev oneW (I : Type) : I → {r : ℝ // 0 < r} := fun _ => ⟨1, one_pos⟩

private theorem product {L : Type*} [RankLat L] {d : I → Deg L (Form v)}
    (hd : ∀ i, (d i).EBase) (t : (Deg.wprod (oneW I) d).Ineq 0) (p q : Probe v) :
    CrossBound d p q 0 := by
  intro J _ f hf a b z hc A B Z
  let g (j : J) : F (RProd (fun _ : I => L)) := WProd.join fun i => f i j
  let D := Deg.wprod (oneW I) d
  have hg (j : J) : D.FinReg (g j) := (Deg.finReg_wprod_join ..).mpr (hf · j)
  let k := p.k q
  have he : Compatible A B Z k := .mixed p q hc
  have h0 : (D.adjust 0 g A B Z k : EReal) ≤ (D.side g (A + B)).energy :=
    le_trans (le_add_of_nonneg_left ((Deg.eBase_wprod _ hd).side g he.left).energy_nonneg) (t hg he)
  have adj := Deg.adjust_wprod (fun _ => 0) hd hg A B Z k
  simp only [smul_zero, Finset.sum_const_zero, one_mul] at adj
  rw [adj, Deg.wprod_side,
      Deg.energy_wprod _ (fun i => (hd i).side _ (add_nonneg he.left he.right))] at h0
  simpa only [g, WProd.get_join, EReal.coe_one, one_mul, zero_add] using h0

variable {C : Sheet} [C.Ab] [C.Length] [C.Complete]
variable {X : C.Ob} {α : Type} [MeasurableSpace α] [Nonempty α]

public theorem total
    {L : Label X.End α} {d : I → Deg C.Cut (Form v)} {p q : Probe v} {l r b : I → α → ℝ}
    (s : ∀ i, CostCert L (d i) p q (l i) (r i) (b i))
    (h : (Deg.wprod
      (fun _ => ⟨1, one_pos⟩)
      (fun i => (d i).comap (Subtype.val : Set.Iic X.full → C.Cut))).Ineq 0)
    : 0 ≤ ∑ i, ∫ x, l i x * r i x - p.k q * b i x ^ 2 ∂L.law :=
  bound s (product (fun i => (s i).base) h p q)

end
end OAI.NumberTheory.BSD.RADCOM.C11.Cost
