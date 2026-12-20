/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Bank.API
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.EllipticRank.Apex.Bank.Earn
import OAI.NumberTheory.EllipticRank.Apex.Burn.Hot

public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum
open Virtual Aero Aero.Inner

open OAI.NumberTheory.BSD.RADCOM

/-- Build costs with Bank arenas at every finite place. -/
theorem from_table [TPM.Buckets] {K : Type} [Field K] [NumberField K]
    {D : Rostrum.Deck} {B : TPM.Board D K} {u : Ultrafilter ℕ+} (T : TPM.Table B u) :
    ∃ C : Config.Costs D.S K, ∀ (p : Nat.Primes) (v : FinEmb K p),
      ∃ R : Arena C v, Bank R := by
  obtain ⟨C, toll⟩ := Rostrum.Winery.ordinary T
  refine ⟨C, fun p v => ?_⟩
  -- Aero.Inner.agree construction, retaining engine witness
  have hd : (fin v).Nominal := ⟨rfl,fun _ => rfl⟩
  let L := Row D.S (Cp p)
  let O : Pool C v :=
    ⟨_,fun r => (fin v).engine r hd L,T.means.hot ⟨p,v⟩,
      fun c hc => ⟨_,fun r => (fin v).engine_empty r hd L hc,
        ((fin v).stable_spot hc).bounded,toll ⟨p,v⟩ c hc⟩⟩
  exact ⟨_,pool_bank O (fun i => hydro (fin v) i hd)⟩

end OAI.NumberTheory.EllipticRank.Apex
