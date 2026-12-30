/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.EC.Endgame
public import OAI.NumberTheory.RankCircuits.XL.Modularity

public section
namespace OAI.NumberTheory.RankCircuits.LT

theorem modularity : XL.Modularity := fun E _ => XL.EC.modular E

end OAI.NumberTheory.RankCircuits.LT
