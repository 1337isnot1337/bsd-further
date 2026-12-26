/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open TensorPrice

variable {K S : Type} [Field K]

/--
The fine device. For a boundary B. Some hidden sites, tiles placed on
hidden sites and a boundary mark for each hidden site.
-/
structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N * J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  [nonempty : Nonempty X]
  mark : X → B

attribute [instance] Device.tiles Device.hidden Device.nonempty

def Device.place {B : Type} (d : Device K S B) (i : d.Tile) : Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)

variable {ι B : Type}

abbrev Device.reindex (d : Device K ι B) (k : S → ι) : Device K S B := {
  d with
  tile := fun i => d.tile i ∘ k
}

lemma Device.place_map (d : Device K ι B) (k : S → ι) (i) (T) :
    d.place i (Obj.map k T) = (d.reindex k).place i T :=
  Obj.map_map ..

end OAI.NumberTheory.Transcendence.Schanuel.Cube
