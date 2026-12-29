/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.BaryBasic
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Barycenters preserve closed convex relations

Project the tuple of barycenters onto the relation in the Euclidean product.
The squared distances add across coordinates. Projecting a point off the relation
would strictly decrease the sum of the three already minimal costs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped BigOperators unitInterval

variable {ι X Y Z : Type*} [Fintype ι] [Nonempty ι] [Cat X] [Cat Y] [Cat Z]

private lemma dist_sq_prod {A B : Type*} [MetricSpace A] [MetricSpace B]
    (p q : WithLp 2 (A × B)) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num), ← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma bar_rel₃ (R : X → Y → Z → Prop)
    (hc : IsClosed {p : X × Y × Z | R p.1 p.2.1 p.2.2})
    (hg : ∀ ⦃x y z⦄, R x y z → ∀ ⦃x' y' z'⦄, R x' y' z' →
      ∀ t, R (chord x x' t) (chord y y' t) (chord z z' t))
    {x : ι → X} {y : ι → Y} {z : ι → Z}
    (h : ∀ i, R (x i) (y i) (z i)) :
    R (bar x) (bar y) (bar z) := by
  let P := WithLp 2 (X × WithLp 2 (Y × Z))
  let tuple (a : X) (b : Y) (c : Z) : P := WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))
  -- The squared-distance comparison adds coordinatewise in the Euclidean product.
  let mix (a b : P) (t : I) := tuple (chord a.fst b.fst t)
    (chord a.snd.fst b.snd.fst t) (chord a.snd.snd b.snd.snd t)
  have cmp (a b : P) (t : I) (p : P) : dist p (mix a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist p a ^ 2 + t * dist p b ^ 2 - (1 - (t : ℝ)) * t * dist a b ^ 2 := by
    simp only [P, dist_sq_prod, mix, tuple, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith only [cn a.fst b.fst t p.fst, cn a.snd.fst b.snd.fst t p.snd.fst,
      cn a.snd.snd b.snd.snd t p.snd.snd]
  let : Space P := ⟨fun a b t => ⟨_, cmp a b t⟩⟩
  let S := {a : P | R a.fst a.snd.fst a.snd.snd}
  have closed : IsClosed S := hc.preimage
    (show Continuous (fun a : P => (a.fst, a.snd.fst, a.snd.snd)) by fun_prop)
  have convex : Geoconvex S := by
    intro a ha b hb t
    have k := cmp a b t (chord a b t)
    rw [dist_chord_left, dist_chord_right] at k
    have e : chord a b t = mix a b t :=
      dist_le_zero.mp (le_of_sq_le_sq (k.trans_eq (by ring)) le_rfl)
    rw [e]
    exact hg ha hb t
  let u i := tuple (x i) (y i) (z i)
  let b := tuple (bar x) (bar y) (bar z)
  have hu (i) : u i ∈ S := h i
  have hp := convex.projects closed.isComplete ⟨_, hu (Classical.ofNonempty)⟩ b
  -- Projecting b cannot lower the total cost since each coordinate minimizes its own.
  have cost (p : P) : (𝔼 i, dist p (u i) ^ 2) =
      barCost x p.fst + (barCost y p.snd.fst + barCost z p.snd.snd) := by
    simp only [P, dist_comm p, dist_sq_prod, u, tuple, WithLp.toLp_fst, WithLp.toLp_snd,
      Finset.expect_add_distrib, barCost]
  have k := Finset.expect_le_expect (s := Finset.univ) (fun i _ => hp.sq_le (hu i))
  rw [Finset.expect_add_distrib, Fintype.expect_const, cost, cost] at k
  have e : b = project S b := by
    apply dist_le_zero.mp
    have low := add_le_add (bar_min x (Set.mem_univ (project S b).fst))
      (add_le_add (bar_min y (Set.mem_univ (project S b).snd.fst))
        (bar_min z (Set.mem_univ (project S b).snd.snd)))
    exact le_of_sq_le_sq (by simpa using (le_sub_iff_add_le.mpr k).trans (sub_nonpos.mpr low)) le_rfl
  exact (show b ∈ S from e.symm ▸ hp.mem)

lemma bar_rel (R : X → Y → Prop) (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hg : ∀ ⦃x y⦄, R x y → ∀ ⦃x' y'⦄, R x' y' → ∀ t, R (chord x x' t) (chord y y' t))
    {x : ι → X} {y : ι → Y} (h : ∀ i, R (x i) (y i)) :
    R (bar x) (bar y) :=
  bar_rel₃ (fun a b (_ : X) => R a b)
    (hc.preimage (continuous_fst.prodMk continuous_snd.fst))
    (fun _ _ _ hp _ _ _ hq => hg hp hq)
    (z := x) h

lemma bar_mem {S : Set X} (hc : IsClosed S) (hg : Geoconvex S)
    {x : ι → X} (h : ∀ i, x i ∈ S) : bar x ∈ S :=
  bar_rel (fun a (_ : X) => a ∈ S)
    (hc.preimage continuous_fst)
    (fun _ _ hp _ _ hq => hg hp hq)
    (y := x) h

lemma map_bar {f : X → Y} (hc : Continuous f)
    (hg : ∀ x y t, f (chord x y t) = chord (f x) (f y) t)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) := by
  refine bar_rel (fun a b => f a = b)
    (isClosed_eq (hc.comp continuous_fst) continuous_snd) ?_ (fun _ => rfl)
  rintro a _ rfl b _ rfl t
  exact hg a b t

lemma _root_.Isometry.map_bar {f : X → Y} (hf : Isometry f)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) :=
  AR.map_bar hf.continuous hf.map_chord x

lemma map_bar₂ {f : X → Y → Z} (hc : Continuous (fun p : X × Y => f p.1 p.2))
    (hg : ∀ x x' y y' t,
      f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t)
    (x : ι → X) (y : ι → Y) :
    f (bar x) (bar y) = bar (fun i => f (x i) (y i)) := by
  refine bar_rel₃ (fun a b c => f a b = c)
    (isClosed_eq (continuous_op f hc continuous_fst continuous_snd.fst) continuous_snd.snd)
    ?_ (fun _ => rfl)
  rintro a b _ rfl a' b' _ rfl t
  exact hg ..

end OAI.NumberTheory.HeckeWeil.AR
