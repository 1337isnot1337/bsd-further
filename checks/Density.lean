import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
import OAI.NumberTheory.BSD.RADCOM.ST.CycloLift
import OAI.NumberTheory.BSD.RADCOM.ST.ScoutDensity
import OAI.NumberTheory.RankCircuits.Analytic.DirSeries.Edge
import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import Lean.Util.CollectAxioms

open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits

example : LogChebot := logChebot

open Lean in
run_cmd do
  for thm in #[``DirSeries.edge, ``XL.Seed.swoop, ``Chebot.of_score, ``cycloLift,
               ``logChebot_of_scout, ``logChebot] do
    let used ← collectAxioms thm
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {thm}"
    logInfo m!"{thm} uses {used}"
