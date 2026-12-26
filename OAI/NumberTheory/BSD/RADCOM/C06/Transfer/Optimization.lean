/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.UpperLower.Basic
import OAI.NumberTheory.Amortize
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Order.PiLex

/-!
# Positive orthant optimization

A lower-extreme point principle for our optimization on states.
Only require compactness when a countable family of control prices
stays bounded; may have uncountably many other prices.
-/

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimization

variable {I K : Type}

@[expose] public section

/--
Lower extreme point of an attainable set of price vectors.
Not only is there no point strictly smaller in the product order,
but not even a nontrivial segment meeting the lower orthant from there.
-/
structure Extreme (S : Set (I → ℝ)) (x : I → ℝ) : Prop where
  mem : x ∈ S
  test {y z : I → ℝ} {a b : ℝ}
    : y ∈ S → z ∈ S → 0 < a → 0 < b → a + b = 1 → a • y + b • z ≤ x → y = x

/-- If controls bounded, ultralimit yields point with prices at most limit prices. -/
def Compact (c : K → I) (S : Set (I → ℝ)) : Prop :=
  ∀ ⦃J : Type⦄ (U : Ultrafilter J) [FreeUl U] (x : J → I → ℝ),
    (∀ j, x j ∈ S) → (∀ n, ∃ r, ∀ᶠ j in (U : Filter J), x j (c n) ≤ r)
      → ∃ y ∈ S, ∀ i r, (∀ᶠ j in (U : Filter J), x j i ≤ r) → y i ≤ r

end

variable {c : K → I} {S : Set (I → ℝ)}

/-- Work with arbitrary filters on small types and all monotone continuous tests. -/
private theorem cluster
    (hc : Compact c S)
    {J : Type} (l : Filter J) [l.NeBot]
    (x : J → I → ℝ) (hx : ∀ j, x j ∈ S) (hc' : ∀ n, ∃ r, ∀ᶠ j in l, x j (c n) ≤ r)
    : ∃ y ∈ S, ∀ g : (I → ℝ) → ℝ,
      Monotone g → Continuous g → ∀ r, (∀ᶠ j in l, g (x j) ≤ r) → g y ≤ r := by
  let U := Ultrafilter.of (l ×ˢ (atTop : Filter ℕ))
  have : FreeUl U := ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩
  have h : Tendsto (@Prod.fst J ℕ) (U : Filter _) l :=
    tendsto_fst.mono_left (Ultrafilter.of_le (l ×ˢ (atTop : Filter ℕ)))
  obtain ⟨y, hy, hly⟩ :=
    hc U
      (fun p => x p.1)
      (fun p => hx _)
      fun n =>
        let ⟨r, hr⟩ := hc' n
        ⟨r, h.eventually hr⟩
  refine ⟨y, hy, ?_⟩
  have t : Tendsto (fun p : J × ℕ => y ⊓ x p.1) U (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_order.2 ⟨?_, ?_⟩
    · intro r hr
      have a : ∀ᶠ p in (U : Filter (J × ℕ)), r < x p.1 i := by
        by_contra! he
        exact hr.not_ge (hly i r he)
      exact a.mono fun p hp => lt_min hr hp
    · intro r hr
      exact Eventually.of_forall fun p => lt_of_le_of_lt (min_le_left _ _) hr
  intro g hg hcg r hr
  exact le_of_tendsto (hcg.continuousAt.tendsto.comp t)
    ((h.eventually hr).mono fun _ hp => (hg inf_le_right).trans hp)

/--
Minimize a coercive cost, an increasing limit of monotone continuous
linear costs. Obtain also extremality for all prices.
-/
private theorem extreme_of_coercive
    (hc : Compact c S)
    (p : Finset K → (I → ℝ) →L[ℝ] ℝ) (mp : ∀ n, Monotone (p n))
    (inc : ∀ x ∈ S, Monotone (fun n => p n x))
    {s : ℝ}
    (hne : ∃ x ∈ S, ∀ n, p n x ≤ s) (coer : ∀ k, ∃ r, ∀ x ∈ S, (∀ n, p n x ≤ s) → x (c k) ≤ r)
    : ∃ x, Extreme S x ∧ ∀ n, p n x ≤ s := by
  classical
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT I
  let F (t : ℝ) (y : I → ℝ) := y ∈ S ∧ ∀ n, p n y ≤ t
  let R := {t | ∃ y, F t y}
  have hs : s ∈ R := hne
  -- Order the epigraph by cost first, breaking ties by the price vector.
  let J := {w : ℝ ×ₗ Lex (I → ℝ) // F (ofLex w).1 (ofLex (ofLex w).2)}
  let f (w : J) := ofLex (ofLex w.val).2
  let cost (w : J) := (ofLex w.val).1
  have : Nonempty J := by
    obtain ⟨y, hy⟩ := hs
    exact ⟨⟨toLex (s, toLex y), hy⟩⟩
  have below (t) (ht : t ∈ R) : ∀ᶠ w in (atBot : Filter J), cost w ≤ t := by
    obtain ⟨y, hy⟩ := ht
    filter_upwards [eventually_le_atBot (⟨toLex (t, toLex y), hy⟩ : J)] with w hw
    exact Prod.Lex.monotone_fst w.val (toLex (t, toLex y)) hw
  obtain ⟨x, xm, hx⟩ := cluster hc atBot f (fun w => w.property.1) fun k =>
    let ⟨r, rp⟩ := coer k
    ⟨r, (below s hs).mono fun w hw => rp _ w.property.1 fun n => (w.property.2 n).trans hw⟩
  have xl (n : Finset K) : p n x ∈ lowerBounds R := fun t ht =>
    hx _ (mp n) (p n).continuous t ((below t ht).mono fun w hw => (w.property.2 n).trans hw)
  let a := sInf R
  have ha : ∀ t ∈ R, a ≤ t := fun _ => csInf_le ⟨_, xl ∅⟩
  have xa (n) : p n x ≤ a := le_csInf ⟨s, hs⟩ (@xl n)
  refine ⟨x, ⟨xm, ?_⟩, fun n => (xa n).trans (ha s hs)⟩

  -- Once the minimum is attained, the same filter below any minimizer
  -- consists of minimizers and compares only their price vectors.
  have min' (i : I) : ∀ y, F a y → (∀ j < i, x j = y j) → x i ≤ y i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro y hy he
      apply hx (· i) (fun _ _ h => h i) (continuous_apply i)
      filter_upwards [eventually_le_atBot (⟨toLex (a, toLex y), hy⟩ : J)] with w hw
      change w.val ≤ toLex (a, toLex y) at hw
      have lb : a ≤ cost w := ha _ ⟨f w, w.property⟩
      have cmp := Prod.Lex.le_iff'.mp hw
      have ec : cost w = a := cmp.1.antisymm lb
      have fw : F a (f w) := by rw [← ec]; exact w.property
      have le : toLex (f w) ≤ toLex y := cmp.2 ec
      rcases le.eq_or_lt with eq | ⟨j, he', hlt⟩
      · exact (congrFun (toLex.injective eq) i).le
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (he' i hij).le
      · exact hlt.le
      · have h := ih j hji (f w) fw fun k hk => (he k (hk.trans hji)).trans (he' k hk).symm
        exact (hlt.not_ge ((he j hji).symm.le.trans h)).elim

  -- The minimum property passes to both pieces of a convex mixture below x.
  have face {y' z' : I → ℝ} {b d : ℝ} (hm : y' ∈ S) (hn : z' ∈ S)
      (hb : 0 < b) (hd : 0 < d) (hbd : b + d = 1) (h : b • y' + d • z' ≤ x) : F a y' := by
    refine ⟨hm, fun n => ?_⟩
    have memR : (a - b * p n y') / d ∈ R := by
      refine ⟨z', hn, fun m => (le_div_iff₀' hd).mpr (le_sub_iff_add_le'.mpr ?_)⟩
      calc
        _ ≤ b * p (n ⊔ m) y' + d * p (n ⊔ m) z' :=
          add_le_add (mul_le_mul_of_nonneg_left (inc y' hm le_sup_left) hb.le)
            (mul_le_mul_of_nonneg_left (inc z' hn le_sup_right) hd.le)
        _ = p (n ⊔ m) (b • y' + d • z') := by rw [map_add, map_smul, map_smul]; rfl
        _ ≤ _ := (mp _ h).trans (xa _)
    refine le_of_mul_le_mul_left ?_ hb
    have weight : b * a + d * a = a := by rw [← add_mul, hbd, one_mul]
    linarith only [weight, (le_div_iff₀' hd).mp (ha _ memR)]

  intro y z a b hy hz ha hb hab h
  have hy' := face hy hz ha hb hab h
  have hz' := face hz hy hb ha ((add_comm ..).trans hab) ((add_comm ..).le.trans h)
  have eq (i : I) : x i = y i ∧ x i = z i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have yi := min' i y hy' fun j hj => (ih j hj).1
      have zi := min' i z hz' fun j hj => (ih j hj).2
      have hh : a * y i + b * z i ≤ x i := h i
      have weight : a * x i + b * x i = x i := by rw [← add_mul, hab, one_mul]
      refine ⟨yi.antisymm ((mul_le_mul_iff_right₀ ha).mp ?_),
        zi.antisymm ((mul_le_mul_iff_right₀ hb).mp ?_)⟩
      · linarith only [hh, weight, mul_le_mul_of_nonneg_left zi hb.le]
      · linarith only [hh, weight, mul_le_mul_of_nonneg_left yi ha.le]
  exact funext fun i => (eq i).1.symm

/--
For a monotone continuous linear cost, almost as good performance
can always be had on an extreme point. Add small coercive regularization.
-/
private theorem extreme_near [Countable K]
    (hc : Compact c S) (nn : ∀ x ∈ S, 0 ≤ x)
    (φ : (I → ℝ) →L[ℝ] ℝ) (mono : Monotone φ)
    {x : I → ℝ} (hx : x ∈ S)
    {s : ℝ} (hs : φ x < s)
    : ∃ y, Extreme S y ∧ φ y ≤ s := by
  obtain ⟨ε, hε, hε'⟩ := (Set.countable_univ (α := K)).exists_pos_forall_sum_le (sub_pos.mpr hs)
  let w (k : K) := ε k / (1 + x (c k))
  have xp (k) : 0 < 1 + x (c k) := add_pos_of_pos_of_nonneg zero_lt_one (nn _ hx _)
  have wp (k) : 0 < w k := div_pos (hε k) (xp k)
  let p (n : Finset K) : (I → ℝ) →L[ℝ] ℝ := φ + ∑ k ∈ n, w k • ContinuousLinearMap.proj (c k)
  have pe (n y) : p n y = φ y + ∑ k ∈ n, w k * y (c k) := by simp [p]
  have mp (n) : Monotone (p n) := by
    intro y z le
    rw [pe, pe]
    exact add_le_add (mono le)
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le _) (wp k).le)
  have inc : ∀ y ∈ S, Monotone (fun n => p n y) := by
    intro y hy m n h
    simp only [pe]
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg h
      fun k _ _ => mul_nonneg (wp k).le (nn y hy _))
  have bound (n) : p n x ≤ s := by
    rw [pe, ← le_sub_iff_add_le']
    refine le_trans (Finset.sum_le_sum ?_) (hε' _ (Set.subset_univ _))
    intro k _
    rw [show w k = _ from rfl, div_mul_eq_mul_div, div_le_iff₀ (xp k)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hε k).le
  have coer : ∀ k, ∃ r, ∀ y ∈ S, (∀ n, p n y ≤ s) → y (c k) ≤ r := by
    intro k
    refine ⟨s / w k, ?_⟩
    intro y hy h
    rw [le_div_iff₀' (wp k)]
    apply le_trans _ (h {k})
    rw [pe, Finset.sum_singleton]
    exact le_add_of_nonneg_left ((map_zero φ).symm.le.trans (mono (nn y hy)))
  obtain ⟨y, ye, yb⟩ := extreme_of_coercive hc p mp inc ⟨x, hx, bound⟩ coer
  exact ⟨y, ye, by simpa [pe] using yb ∅⟩

/--
A closed convex upper set containing the lower extreme points of a nonnegative
price set also contains the whole set if its control prices give compactness.
-/
public theorem dominates [Countable K]
    (hc : Compact c S) (nn : ∀ x ∈ S, 0 ≤ x)
    {G : Set (I → ℝ)} (cl : IsClosed G) (cv : Convex ℝ G) (up : IsUpperSet G)
    (dom : ∀ x, Extreme S x → x ∈ G) :
    S ⊆ G := by
  intro x hx
  by_contra h
  obtain ⟨φ, s, hs, lb⟩ := geometric_hahn_banach_point_closed cv cl h
  have mono : Monotone φ := by
    obtain ⟨z, hz, -⟩ := extreme_near hc nn 0 (fun _ _ _ => le_rfl) hx (lt_add_one _)
    have wz := dom z hz
    intro y y' hy
    refine le_of_amortized (φ z - s) fun n _ => ?_
    have hloc : s < φ (z - (n : ℝ) • (y - y')) :=
      lb _ (up (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
        (smul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.mpr hy)))) wz)
    rw [map_sub, map_smul, map_sub, smul_eq_mul] at hloc
    linarith only [hloc]
  obtain ⟨y, hy, le⟩ := extreme_near hc nn φ mono hx hs
  exact le.not_gt (lb y (dom y hy))

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimization
