/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Pair

noncomputable section

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sub

open NSA Growth


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

theorem lift_flag (u : V.Sub) (f : V.Sub → G.R) (l : Legal f := by legal) :
    u.flag.lift f = f u - f ⊥ := by
  have k := Piece.integral_stair (G:=G) 1 G.mod_one (f u - f ⊥)
  rw [Scale.res_one, one_mul] at k
  rw [← k]
  layer t
  rw [cut_flag,Flag.cut_zero]
  split_ifs <;> rtrop

theorem tr_flag (u : V.Sub) : u.flag.tr = u.dim := by
  rw [Flag.tr, u.lift_flag _, dim_bot, sub_zero]

theorem pair_flag (u : V.Sub) (X : V.Flag) : u.flag.pair X = X.moment u := by
  rw [Flag.pair, u.lift_flag _, Flag.moment_bot, sub_zero]
