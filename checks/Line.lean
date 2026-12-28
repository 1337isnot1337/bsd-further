module
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

open OAI.NumberTheory.Transcendence
open Tensor Schanuel.TensorPrice

private theorem line_of_wire_laws
    (laws : ∀ {K S : Type} [Field K], (K →+* ℂ) → ∀ p : Price K S, WireGeometry.WireLaws p.d) :
    ∃ p : Price ℚ (EuclideanSpace ℝ (Fin 1)), p.d = dist := by
  letI : Laws := ⟨fun σ p => laws σ p⟩
  exact Laws.line

#print axioms line_of_wire_laws
#print axioms OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.line
