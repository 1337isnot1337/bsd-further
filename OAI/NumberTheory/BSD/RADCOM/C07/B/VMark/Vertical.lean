/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PECDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.HullDefs
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.VMark

variable
  {T : Tower} {h : Color} {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P]
  (v : VMark T h W P)
  {y : Finset ℕ}

def packetKer (B : Box) (w : ℝ) (i : ℕ) (g : (h.curve T.E).dyadic) (b : ℝ) :=
  (v.vertical B w).gen.closeCut (Pen.dpDom v.y) (v.yKer B w i g b)

abbrev packetTail (y : Finset ℕ) (i : ℕ) (b : ℝ) : Set (HMat ℕ) :=
  Pen.dpHull y fun A => b < A.diagonal i

theorem vertical_bun (B w) : (v.vertical B w).Bun := fun _ _ => W.bundle_vertex _ _

theorem Actions.vertical_pd {v : VMark T h W P} (hv : v.Actions y) (B w) : (v.vertical B w).PD y :=
  ⟨hv.pd.ex.pushT _, hv.pd.linear.pushT _, hv.pd.supp, hv.pd.dom⟩

structure PacketCuts (y : Finset ℕ) : Prop where
  pec {i} : i ∈ y → ∀ B w g b, (v.vertical B w).PEC (packetTail y i b) (v.packetKer B w i g b)
  dp {i} {A : HMat ℕ} : i ∈ y → A.DP y → ∀ B w g b, v.packetKer B w i g b A = v.q.axes A i B w g b

end OAI.NumberTheory.BSD.RADCOM.VMark
