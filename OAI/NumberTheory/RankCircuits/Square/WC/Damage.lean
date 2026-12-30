/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable {X₀ Y₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀} {b₀ : W.Bundle Y Y₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p} {j : ∀ p, Y₀ p ⟶ₕ Y' p}
  {s : Scale}

/-- At a prime of specialisation, first restrict the reduced domain to the
source lattice image. The remaining graph wear measures how much of its
image under the specialised map lies outside the target lattice image. -/
theorem Spec.wear_graphOver [W.Sound] {f f'} (hf : a.Spec b p f f')
    (i : ∀ p, X₀ p ⟶ₕ X' p) (j : ∀ p, Y₀ p ⟶ₕ Y' p) (U : X.Sub) :
    (a ×ᵥ b).wear (fun p => (i p).prod (j p)) (f.graphOver U) p =
      a.wear i U p + (f'.image (a.red p U ⊓ (i p).range)).leak (j p).range := by
  have preimage : ((Hom.id _).pair f').preimage ((i p).range.prod (j p).range) =
      (i p).range ⊓ f'.preimage (j p).range := by
    ext
    simp
  rw [wear, hf.graphOver, range_prod_eq, Hom.graphOver_eq_image, Hom.leak_image,
    preimage, Sub.leak_inf, Hom.leak_image, wear]

theorem wear_eq_of_surjective (a : W.Bundle X X') (b : W.Bundle Y Y')
    (U : (X ×ₕ Y).Sub) (V : X.Sub) (hi : (i p).Surjective) (hj : (j p).Surjective) :
    (a ×ᵥ b).wear (fun p => (i p).prod (j p)) U p = a.wear i V p := by
  have etop : (⊤ : (X' p).Sub).prod (⊤ : (Y' p).Sub) = ⊤ := by
    ext
    simp
  simp [wear, range_prod_eq, hi.range, hj.range, etop]

theorem pole_affordable [C.Compact] [W.Sound] (a : W.Bundle X X') (b : W.Bundle Y Y')
    (f : X ⟶ₕ Y) :
    t.r.Mod (a.pole b f) ↔ t.r.Mod ((a ×ᵥ b).d f.graph) := by
  unfold pole
  rtrop

namespace Shrink

variable (h : a.Shrink a₀ i s) (k : b.Shrink b₀ j s)
include h k

variable [C.Compact] [W.Graded]

/-- The graph over any subspace has the same fee as that subspace if both
models specialise at each paying prime where either lattice map is not surjective. -/
theorem fee_graphOver (f : X ⟶ₕ Y) (U : X.Sub)
    (hf : ∀ p ∈ t.pays, ((∃ g, a.Spec b p f g) ∧ (∃ g, a₀.Spec b₀ p f g)) ∨
      ((i p).Surjective ∧ (j p).Surjective)) :
    (a ×ᵥ b).fee (fun p => (i p).prod (j p)) (f.graphOver U) = a.fee i U := by
  refine Scale.sumOn_congr t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _) ?_
  intro p hp
  rcases hf p hp with ⟨⟨g, hg⟩, ⟨g₀, hg₀⟩⟩ | ⟨hi, hj⟩
  · have maps : g.image (i p).range ≤ (j p).range := by
      have u := hg.comp (h.spec hp)
      have v := (k.spec hp).comp hg₀
      rw [Hom.comp_id] at u
      rw [Hom.id_comp] at v
      rw [← Hom.image_top, ← Hom.image_comp, u.unique v, Hom.image_comp]
      exact Hom.image_le_range ..
    rw [hg.wear_graphOver i j, add_eq_left, Sub.leak_eq_zero]
    exact (g.image_mono inf_le_right).trans maps
  · exact wear_eq_of_surjective a b _ _ hi hj

theorem mod_pole (f : X ⟶ₕ Y) :
    t.r.Mod (a₀.pole b₀ f) ↔ t.r.Mod (a.pole b f) := by
  rw [pole_affordable,pole_affordable]
  exact (h.prod k).mod_degree _

/-- Shrinking adds the graph fee to the pole and subtracts the source fee. -/
theorem pole_change (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f +
      (a ×ᵥ b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ := by
  have d := (h.prod k).degree ((a.pole_affordable b f).mp pf)
  unfold pole
  rtrop -triggers only [d, h.volume]

/-- In particular the pole doesn't change when both the larger and smaller
labels specialise (at primes where the shrinking matters). -/
theorem pole_eq (f : X ⟶ₕ Y) (pf : t.r.Mod (a.pole b f))
    (hf : ∀ p ∈ t.pays, ((∃ g, a.Spec b p f g) ∧ (∃ g, a₀.Spec b₀ p f g)) ∨
      ((i p).Surjective ∧ (j p).Surjective)) :
    a₀.pole b₀ f =ₐ[s.v] a.pole b f := by
  have fees := h.fee_graphOver k f ⊤ hf
  rw [Hom.graphOver_top] at fees
  simpa only [fees, add_sub_cancel_right] using h.pole_change k f pf

end Shrink

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
