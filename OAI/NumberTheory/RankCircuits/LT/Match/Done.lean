/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Match.Count
public import OAI.NumberTheory.RankCircuits.LT.Match.Cubic
public import OAI.NumberTheory.RankCircuits.LT.Match.Dome

/-! Supply descent by cyclic trace comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

theorem bundle
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {t : Flight F E} {S a} (h : t.Summit S a)
    : Bundle t S a :=
  bundle_of (Ade.dome E (by norm_num : (0 : ℝ) < 1)) h (fun _ => Setup.count)

end OAI.NumberTheory.RankCircuits.LT.Match
