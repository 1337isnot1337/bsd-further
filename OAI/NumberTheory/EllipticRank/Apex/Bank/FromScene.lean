/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.RankCircuits.PF.Menu
import OAI.NumberTheory.EllipticRank.Apex.Bank.Earn
import OAI.NumberTheory.EllipticRank.Apex.Burn.Hot
import OAI.NumberTheory.RankCircuits.Aero.Result

public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

variable {S : Scene}

/-- Build costs with Bank arenas at every finite place. -/
theorem from_formula {K : Type} [Field K] [NumberField K] (F : PF.Formula S K) :
    ∃ C : Config.Costs S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  let C := AeroCost.costs F
  refine ⟨C, fun p v => ?_⟩
  -- Aero.Inner.agree construction, retaining engine witness
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row S (Cp p)
  let O : Pool C v :=
    ⟨_,fun r => (fin v).engine r hd L,F.hot ⟨p,v⟩,
      fun _ hc => ⟨_,fun r => (fin v).engine_empty r hd L hc,
        ((fin v).stable_spot hc).bounded,rfl⟩⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
