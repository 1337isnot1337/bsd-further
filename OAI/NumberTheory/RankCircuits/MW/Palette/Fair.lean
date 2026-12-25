/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Palette.Doublet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Palette

open NSA Growth HX HX.Obj Square Cabinet Tango
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

variable
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S} {ι : Type} [Fintype ι] [DecidableEq ι]
  (P : Palette R ι)

open Basin Assembly

variable {B : Basin R} {s : ℝ}

/-- Interpret marked prices and energy at the scale set by the basin rate. -/
def market (eq : B.rate = P.ρ * s) : Market ι B.Pt where
  R := pigment C.E
  fine := fine C.E
  seg := Basin.seg
  cat := Basin.cat
  joint := Basin.joint
  Reg := P.Reg
  Price := P.spot
  Energy L := P.Energy s L
  epi _ _ := B.epi _
  restore := by
    intro W v Y r t pos X h p
    obtain ⟨Z, k, c, q, a⟩ := restore (P.works v) Y t pos p
    exact ⟨Z, k, cool r c, q, a⟩
  energy_nn := by
    rintro L X J ⟨e, _, h⟩
    exact nonneg_of_mul_nonneg_right ((HasSt.zero.le h).mpr (.of_le (R.energy_nn ..)))
      (P.scale_pos eq).2
  bg _ v := doublet eq v

theorem post (eq : B.rate = P.ρ * s)
    {X : B.Pt} (g : P.Reg X)
    {L : Pole ι} {J}
    (p : Capped (R.pulse (P.loop L) false X.flag) (s * J)) (n : NearLower (P.Energy s L) X J)
    : (P.market eq).Post X L J where
  reg := g
  pos := nonneg_of_mul_nonneg_right (p.down (.of_le (R.energy_nn ..))).nonneg (P.scale_pos eq).2
  near := n
  koszul W z h v a price := by
    obtain ⟨h₁, h₂, u, w, k⟩ := split v a g price p
    refine ⟨h₁, h₂, u, w, (mul_le_mul_iff_right₀ B.pos).mp (k.trans_eq ?_)⟩
    rw [eq]
    ring
