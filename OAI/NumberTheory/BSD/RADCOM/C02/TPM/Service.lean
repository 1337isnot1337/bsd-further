/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Board
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Capacity
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Foundation
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Parity
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Roll
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Seed
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Symmetry
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Cloud
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Warmup
import OAI.NumberTheory.HeckeWeil.T.Proof

namespace OAI.NumberTheory.BSD.RADCOM

public theorem TPM.table_done : TPM.TableTheorem := by
  intro E _ _ _ D K _ _ B u hu
  exact (TPM.cloud_exists B hu).map TPM.Table.mk

public theorem TPM.assemble (h₁ : TPM.BoardTheorem) (h₂ : TPM.TableTheorem) : TPM.Theorem :=
  ⟨h₁, h₂⟩

/-- Use the same deck and table existence theorems for both rank estimates. -/
public theorem TPM.supply : TPM.Theorem :=
  @TPM.assemble
    (@TPM.board_done (@TPM.Seed.done (@HeckeWeil.T.API.toTargetAPI HeckeWeil.T.api))
      (@TPM.grow (@TPM.foundation (@TPM.Shear.bonus TPM.Tile.capacity))) TPM.warmup
      TPM.symmetrize TPM.parity) @TPM.table_done

end OAI.NumberTheory.BSD.RADCOM
