/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Exact Gaussian widths on Euclidean patches

We apply the flat law to the rates induced by the price on the patch.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Ice

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {S K E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rates_d (p : Ice S K) (a b : S) :
    p.price.toLabelPrice.d a b = p.dist a b := by
  classical
  rw [LabelPrice.d, Raw.edge_label]
  let f (i : Bool) := if i then b else a
  change p.price.toLabelPrice.width f = _
  have e : (Set.finite_range f).toFinset = {a,b} := by ext; simp [f, eq_comm]
  rw [p.price.toLabelPrice_width, e, QPrice.dist_eq]

public lemma gaussian [Infinite K] [DecidableEq S] (p : Ice S K) {C : Set E} (hc : Convex ℝ C)
    (f : E → S) (hd : ∀ x ∈ C, ∀ y ∈ C, p.dist (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (hsc : (s : Set E) ⊆ C) :
    p.width (s.image f) = OAI.NumberTheory.HeckeWeil.T.width s := by
  classical
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  have := hs.to_subtype
  let q := p.price.toLabelPrice
  have D (a b : S) : q.d a b = p.dist a b := rates_d p a b
  have W {I : Type} [Finite I] [Nonempty I] (g : I → S) :
      q.width g = p.width (Set.finite_range g).toFinset := p.price.toLabelPrice_width g
  have jc : WidthConvex q := by
    intro I _ _ a b z t ht h
    let := Fintype.ofFinite I
    have e (f : I → S) : q.width f = (p.pull f).width Finset.univ := by
      rw [W, QPrice.pull_width, show (Set.finite_range f).toFinset = Finset.univ.image f by ext; simp]
    rw [e,e,e]
    exact p.joint_width _ _ _ _ ht (fun i => by simpa only [Between, D] using h i)
  have h := WidthConvex.flat q jc hc f (fun x hx y hy => (D ..).trans (hd x hx y hy)) hs hsc
  rw [W, ← HeckeWeil.T.width_W, show (Set.finite_range (fun i : s => f i)).toFinset =
    s.image f by ext; simp] at h
  exact h

public lemma gaussian_full [Infinite K] (p : Ice E K) (hd : ∀ x y, p.dist x y = dist x y)
    {s : Finset E} (hs : s.Nonempty) :
    p.width s = OAI.NumberTheory.HeckeWeil.T.width s := by
  classical
  simpa using p.gaussian (convex_univ) id (fun x _ y _ => hd x y) hs (Set.subset_univ _)

end OAI.NumberTheory.BSD.RADCOM.TPM.Ice
