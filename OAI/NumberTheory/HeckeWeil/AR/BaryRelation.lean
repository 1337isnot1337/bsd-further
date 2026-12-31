/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.BaryBasic

/-!
# Barycenters preserve closed convex relations

Move a related triple a fraction t toward each sample triple. On average
the sum of squared distances to the barycenters is at most 1 - t times
its old value plus a term quadratic in t. Thus its infimum is zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped BigOperators unitInterval

variable {ι X Y Z : Type*} [Fintype ι] [Nonempty ι] [Cat X] [Cat Y] [Cat Z]

/-- Averaging the chord inequality cancels the linear contribution of the
sample cost, since the barycenter minimizes that cost. -/
private lemma bar_step (x : ι → X) (p : X) (t : I) :
    (𝔼 i, dist (bar x) (chord p (x i) t) ^ 2) ≤
      (1 - (t : ℝ)) * dist (bar x) p ^ 2 + (t : ℝ) ^ 2 * barCost x (bar x) := by
  have avg := Finset.expect_le_expect (s := Finset.univ) fun i _ => cn p (x i) t (bar x)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, fun i => dist_comm (bar x) (x i), fun i => dist_comm p (x i)] at avg
  have hmin : barCost x (bar x) ≤ barCost x p := bar_min x (Set.mem_univ p)
  have ht := unitInterval.nonneg t
  have ht' := unitInterval.one_minus_nonneg t
  unfold barCost at hmin ⊢
  linear_combination avg + (1 - (t : ℝ)) * (t : ℝ) * hmin

lemma bar_rel₃ (R : X → Y → Z → Prop)
    (hc : IsClosed {p : X × Y × Z | R p.1 p.2.1 p.2.2})
    (hg : ∀ ⦃x y z⦄, R x y z → ∀ ⦃x' y' z'⦄, R x' y' z' →
      ∀ t, R (chord x x' t) (chord y y' t) (chord z z' t))
    {x : ι → X} {y : ι → Y} {z : ι → Z}
    (h : ∀ i, R (x i) (y i) (z i)) :
    R (bar x) (bar y) (bar z) := by
  let S := {p : X × Y × Z | R p.1 p.2.1 p.2.2}
  let E (p : X × Y × Z) :=
    dist (bar x) p.1 ^ 2 + dist (bar y) p.2.1 ^ 2 + dist (bar z) p.2.2 ^ 2
  let C := barCost x (bar x) + barCost y (bar y) + barCost z (bar z)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have ne : S.Nonempty := ⟨(x i, y i, z i), h i⟩
  have bd : BddBelow (E '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  let d := sInf (E '' S)
  -- Each chord stays in S. Average over the same sample index in all coordinates.
  have step (t : I) (r : ℝ) (hr : r ∈ E '' S) :
      d ≤ (1 - (t : ℝ)) * r + (t : ℝ) ^ 2 * C := by
    obtain ⟨⟨a, b, c⟩, hp, rfl⟩ := hr
    let q i := (chord a (x i) t, chord b (y i) t, chord c (z i) t)
    have low (i) : d ≤ E (q i) := csInf_le bd ⟨q i, hg hp (h i) t, rfl⟩
    have avg := Finset.le_expect Finset.univ_nonempty (fun i _ => low i)
    simp only [q, E, Finset.expect_add_distrib] at avg
    dsimp only [E, C]
    linear_combination avg + bar_step x a t + bar_step y b t + bar_step z c t
  -- Pass to the infimum, cancel t, then let t tend to zero.
  have bound (t : I) (ht : t ∈ Set.Ioi (0 : I)) : d ≤ (t : ℝ) * C := by
    have hd : d ≤ (1 - (t : ℝ)) * d + (t : ℝ) ^ 2 * C :=
      le_on_closure (step t) continuousOn_const (by fun_prop) (csInf_mem_closure (ne.image E) bd)
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ) from ht)
    linear_combination hd
  have hz : (0 : I) ∈ closure (Set.Ioi (0 : I)) := isGLB_Ioi.mem_closure ⟨1, zero_lt_one⟩
  have hd : d ≤ 0 := by
    simpa using le_on_closure bound continuousOn_const (by fun_prop) hz
  refine hc.closure_eq.subset (show (bar x, bar y, bar z) ∈ closure S from ?_)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ :=
    exists_lt_of_csInf_lt (ne.image E) (hd.trans_lt (sq_pos_of_pos hε))
  refine ⟨p, hp, ?_⟩
  simp only [Prod.dist_eq, max_lt_iff]
  have small {r : ℝ} (hr : r ^ 2 ≤ E p) : r < ε :=
    lt_of_pow_lt_pow_left₀ 2 hε.le (hr.trans_lt he)
  have xy : dist (bar x) p.1 ^ 2 + dist (bar y) p.2.1 ^ 2 ≤ E p :=
    le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨small ((le_add_of_nonneg_right (sq_nonneg _)).trans xy),
    small ((le_add_of_nonneg_left (sq_nonneg _)).trans xy),
    small (le_add_of_nonneg_left (by positivity))⟩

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
