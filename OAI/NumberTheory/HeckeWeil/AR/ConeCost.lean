/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.ConvexCost
public import OAI.NumberTheory.HeckeWeil.AR.Axial

/-!
# HN of cone costs

For a cone cost f (convex l.s.c. homogeneous), the HN optimizer p
is characterized by the support inequality

`-pair x p ≤ f x` with equality at `x = p`.

When the cost can be negative, project zero onto the sublevel at `-1`.
The projection inequality gives the supporting vector after rescaling.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

section
variable {X : Type*} [Cone X] {f g : X → WithTop ℝ}

lemma ConeHomog.zero (hf : ConeHomog f) : f 0 = 0 := by simpa using hf le_rfl 0

lemma ConeHomog.add (hf : ConeHomog f) (hg : ConeHomog g) :
    ConeHomog (fun x => f x + g x) := by
  intro t ht x
  dsimp
  rw [hf ht, hg ht, WT.mul_add]

lemma ConeHomog.mul (hf : ConeHomog f) (c : ℝ) :
    ConeHomog (fun x => ↑c * f x) := by
  intro t ht x
  dsimp
  rw [hf ht, mul_left_comm]

lemma ConeHomog.convex_iff (hf : ConeHomog f) :
    GeoConvex f ↔ ∀ x y, f (cadd x y) ≤ f x + f y := by
  constructor
  · intro h x y
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [cadd_eq, hf h2]
    refine (WT.mul_le h2 (h ..)).trans ?_
    rw [coe_halfTime, WT.mul_add, ← mul_assoc, ← WithTop.coe_mul,
      ← mul_assoc _ _ (f y), ← WithTop.coe_mul]
    norm_num
  · intro h x y t
    rw [chord_eq_cadd]
    refine (h ..).trans ?_
    rw [hf (sub_nonneg.mpr t.property.2), hf t.property.1]

namespace ConeCost

lemma zero (hf : ConeCost f) : f 0 = 0 := hf.homog.zero
lemma cadd (hf : ConeCost f) (x y : X) : f (cadd x y) ≤ f x + f y :=
  hf.homog.convex_iff.mp hf.convex x y

lemma add (hf : ConeCost f) (hg : ConeCost g) : ConeCost (fun x => f x + g x) :=
  ⟨hf.convex.add hg.convex, hf.lsc.add hg.lsc, hf.homog.add hg.homog⟩

lemma mul (hf : ConeCost f) {c : ℝ} (hc : 0 ≤ c) : ConeCost (fun x => ↑c * f x) :=
  ⟨hf.convex.mul hc, hf.lsc.wtMul hc, hf.homog.mul c⟩

end ConeCost

lemma neg_pair_cost (p : X) : ConeCost (fun x => ↑(-pair x p : ℝ)) where
  convex := geoConvex_coe.mpr (fun x y t => by linarith [pair_chord x y p t])
  lsc := (WithTop.continuous_coe.comp
    (continuous_id.pair continuous_const).neg).lowerSemicontinuous
  homog := fun _ ht x => by beta_reduce; rw [pair_dil_left ht, ← mul_neg, WithTop.coe_mul]

/-- A supporting vector gives a quadratic gap for the objective, hence a unique minimizer. -/
private lemma isHN_iff_of_support {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) (x : X) :
    IsHN f x ↔ x = p := by
  have gap (y : X) :
      ↑((dist y p ^ 2 - size p ^ 2) / 2 : ℝ) ≤ objective f y := by
    refine le_trans ?_ (add_le_add (hs y) le_rfl)
    rw [← WithTop.coe_add, WithTop.coe_le_coe, dist_sq_eq]
    linarith
  have top : objective f p ≤ ↑(-(size p ^ 2) / 2 : ℝ) := by
    refine (add_le_add hv le_rfl).trans ?_
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    linarith
  constructor
  · intro hx
    have h := WithTop.coe_le_coe.mp ((gap x).trans ((hx p).trans top))
    exact dist_le_zero.mp (by nlinarith)
  · rintro rfl y
    refine top.trans (le_trans ?_ (gap y))
    exact WithTop.coe_le_coe.mpr (by linarith [sq_nonneg (dist y x)])

lemma IsHN.of_support {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    IsHN f p :=
  (isHN_iff_of_support hv hs p).mpr rfl

private lemma ConeCost.exists_support (hf : ConeCost f) :
    ∃ p, f p ≤ ↑(-(size p ^ 2) : ℝ) ∧ ∀ x, ↑(-pair x p : ℝ) ≤ f x := by
  let S := {x | f x ≤ ↑(-1 : ℝ)}
  have scale {x : X} {a : ℝ} (ha : 0 < a) (hx : f x ≤ ↑(-a : ℝ)) : dil a⁻¹ x ∈ S := by
    have h := WT.mul_le (inv_pos.mpr ha).le hx
    rwa [← hf.homog (inv_pos.mpr ha).le, ← WithTop.coe_mul, mul_neg, inv_mul_cancel₀ ha.ne'] at h
  by_cases hn : S.Nonempty
  · have hc : Geoconvex S := by
      intro x hx y hy t
      refine (hf.convex.bound hx hy t).trans ?_
      exact WithTop.coe_le_coe.mpr (by ring_nf; exact le_rfl)
    obtain ⟨p, hp⟩ : ∃ p, Projects S 0 p := ⟨_, hc.projects (hf.lsc.isClosed_preimage _).isComplete hn 0⟩
    have hfp : f p ≤ ↑(-1 : ℝ) := hp.mem
    have hpos : 0 < size p ^ 2 := by
      refine sq_pos_of_ne_zero (mt size_eq_zero.mp fun e => ?_)
      rw [e, hf.zero] at hfp
      exact (not_le.mpr (show (-1 : ℝ) < 0 by norm_num)) (WithTop.coe_le_coe.mp hfp)
    refine ⟨dil (size p ^ 2)⁻¹ p, ?_, fun x => WT.upper fun b hb => ?_⟩
    · rw [hf.homog (by positivity), size_dil (by positivity)]
      refine (WT.mul_le (by positivity) hfp).trans ?_
      rw [← WithTop.coe_mul, WithTop.coe_le_coe, mul_pow, inv_pow]
      field_simp
      exact le_rfl
    -- A short step towards any test vector stays in the sublevel after rescaling.
    obtain ⟨t, ht, htb⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 from one_pos) b
    have ha := sub_pos.mpr htb
    have hy : f (AR.cadd p (dil t x)) ≤ ↑(-(1 - b * t) : ℝ) := by
      refine (hf.cadd ..).trans ?_
      rw [hf.homog ht.le]
      refine (add_le_add hfp (WT.mul_le ht.le hb.le)).trans ?_
      rw [← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
    have h := hp.sq_le (scale ha hy)
    rw [dist_origin_left, dist_origin_left, dist_sq_eq, pair_comm p,
      pair_dil_left (inv_pos.mpr ha).le, pair_cadd_left, pair_dil_right ht.le, pair_comm p x] at h
    rw [WithTop.coe_le_coe, pair_dil_right (by positivity), ← mul_neg, inv_mul_le_iff₀ hpos]
    field_simp at h
    exact le_of_mul_le_mul_left (by linarith) ht
  · refine ⟨0, by simp [hf.zero], fun x => WT.upper fun b hb => ?_⟩
    rw [WithTop.coe_le_coe, pair_zero_right, neg_zero]
    by_contra! h
    exact hn ⟨_, scale (neg_pos.mpr h) (by simpa using hb.le)⟩

lemma ConeCost.isHN (hf : ConeCost f) : IsHN f (hn f) := by
  obtain ⟨p, hv, hs⟩ := hf.exists_support
  have h : ∃ x, IsHN f x := ⟨p, .of_support hv hs⟩
  rw [hn, dite_eq_left h]
  exact h.choose_spec

lemma IsHN.value_le {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p ≤ ↑(-(size p ^ 2) : ℝ) := by
  obtain ⟨x, hv, hs⟩ := hf.exists_support
  rwa [(isHN_iff_of_support hv hs p).mp hp]

lemma IsHN.support {p : X} (hp : IsHN f p) (hf : ConeCost f) (x : X) :
    ↑(-pair x p : ℝ) ≤ f x := by
  obtain ⟨q, hv, hs⟩ := hf.exists_support
  rw [(isHN_iff_of_support hv hs p).mp hp]
  exact hs x

lemma IsHN.value {p : X} (hp : IsHN f p) (hf : ConeCost f) :
    f p = ↑(-(size p ^ 2) : ℝ) :=
  (hp.value_le hf).antisymm (by simpa only [pair_self] using hp.support hf p)

namespace ConeCost
variable (hf : ConeCost f)
include hf

lemma support (x : X) : ↑(-pair x (hn f) : ℝ) ≤ f x :=
  hf.isHN.support hf x

lemma value : f (hn f) = ↑(-(size (hn f) ^ 2) : ℝ) :=
  hf.isHN.value hf

lemma objective_hn : objective f (hn f) = ↑(-(size (hn f) ^ 2) / 2 : ℝ) := by
  rw [objective, hf.value, ← WithTop.coe_add]
  congr 1
  ring

lemma unique {p : X} (hp : IsHN f p) : hn f = p :=
  (isHN_iff_of_support (hp.value_le hf) (hp.support hf) _).mp hf.isHN

lemma hn_eq {p : X}
    (hv : f p ≤ ↑(-(size p ^ 2) : ℝ)) (hs : ∀ x, ↑(-pair x p : ℝ) ≤ f x) :
    hn f = p :=
  hf.unique (.of_support hv hs)

lemma hn_mul {c : ℝ} (hc : 0 ≤ c) :
    hn (fun x => ↑c * f x) = dil c (hn f) := by
  apply (hf.mul hc).hn_eq
  · rw [hf.homog hc, hf.value, size_dil hc, ← WithTop.coe_mul, ← WithTop.coe_mul,
      WithTop.coe_le_coe]
    linarith
  · intro x
    rw [pair_dil_right hc, ← mul_neg, WithTop.coe_mul]
    exact WT.mul_le hc (hf.support x)

end ConeCost
end

section
variable {X : Type*} [AxialCone X] {f : X → WithTop ℝ} (hf : ConeCost f)
include hf

lemma ConeCost.shift_eq {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ))
    (x : X) (t : ℝ) : f (shift x t) = f x + ↑(t * a : ℝ) := by
  apply le_antisymm
  · simpa [h] using hf.cadd x (anchor t)
  · rw [WT.slide_le, ← neg_mul]
    simpa [h] using hf.cadd (shift x t) (anchor (-t))

lemma ConeCost.len_hn {a : ℝ} (h : ∀ t, f (anchor t) = ↑(t * a : ℝ)) :
    len (hn f) = -a := by
  have w (t : ℝ) : -(t * len (hn f)) ≤ t * a := by
    have w := hf.support (anchor t)
    rwa [h t, pair_comm, pair_anchor, WithTop.coe_le_coe] at w
  linarith [w 1, w (-1)]

end

end OAI.NumberTheory.HeckeWeil.AR
