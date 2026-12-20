/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Width
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.TensorRate.Triangle
import OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound
import OAI.NumberTheory.Transcendence.TensorRate.FlatDiagonal

/-!
# Flat diagonal theorem

Supply the inputs for the DiagonalPrice proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open DiagonalPrice
open scoped Classical

variable {K S I E : Type} [Field K]

/-- Joint convexity is only needed for widths of nonempty finite configurations. -/
@[expose] public def WidthConvex (p : LabelPrice K S) : Prop :=
  ∀ {I : Type} [Finite I] [Nonempty I] (f g h : I → S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) = t * p.d (f i) (g i) ∧
      p.d (h i) (g i) = (1 - t) * p.d (f i) (g i)) →
    p.width h ≤ (1 - t) * p.width f + t * p.width g

namespace WidthConvex

/-- Expanding shared labels in coordinates. -/
lemma shared_expansion (I X : Type) [Finite I] [Nonempty I] [Fintype X] [DecidableEq (I → X)] :
    shared I X K = ∑ x, (fun y => if y = (fun _ => x) then 1 else 0) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite (I → X)
  funext y
  simpa using Layout.sum_shared_mul (fun z => if y = z then (1 : K) else 0)

/-- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : LabelPrice K S) (f : E → S) (s : Finset E) : ℝ :=
  p.width (fun i : s => f i)

lemma wid_eq [Finite I] (p : LabelPrice K S) (f : E → S)
    {s : Finset E} (i : I → E) (h : Set.range i = s) :
    wid p f s = p.width (f ∘ i) := by
  have e : Set.range (f ∘ (Subtype.val : s → E)) = Set.range (f ∘ i) := by
    simp [Set.range_comp, h]
  exact le_antisymm (p.width_mono e.le) (p.width_mono e.ge)

lemma wid_image (p : LabelPrice K S) (f : E → S) (r : Finset I) (i : I → E) :
    wid p f (r.image i) = p.width (f ∘ i ∘ (Subtype.val : r → I)) :=
  wid_eq p f _ (by simp [Set.range_comp])

lemma wid_mono (p : LabelPrice K S) (f : E → S) :
    Monotone (wid p f) := fun _ _ h =>
  p.width_mono (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,h x.property⟩,rfl⟩)

/-- Copy a bit from sites A, charging the price increment from A∩B to B.
`Reads` calculation via TensorClass.diag; cf. also Raw.label_pow.
-/
lemma wid_submodular [Infinite K] (p : LabelPrice K S) (f : E → S) :
    IntersectingSubmodular (wid p f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let L := Layout.shared (f ∘ a) (Fin 2)
  let t (j : Fin 2) (x : A → Fin 2) : K := if x = (fun _ => j) then 1 else 0
  have read (k) : Reads L t ((f ∘ i) k) := by
    intro j ℓ x y hx hy h
    simp [t] at hx hy
    subst x; subst y
    exact h ⟨_,(Finset.mem_inter.mp k.property).1⟩ rfl
  let c := Sum.elim a b
  have stamp' : (stamp L t (f ∘ b)).obj = (Raw.label K (f ∘ c) (Fin 2)).obj := by
    symm
    rw [Raw.obj_eq]
    refine .inl ⟨Equiv.sumArrowEquivProdArrow .., fun _ _ _ h =>
      ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, ?_⟩
    intro x
    simp only [Raw.label, stamp, Raw.of, shared_expansion, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [tmul_apply, t, ite_mul, one_mul, zero_mul, ← ite_and]
    simp [funext_iff]
  let := LabelCopyBound.holds
  have h := LabelCopyBound.copy p L t (f ∘ i) (f ∘ b) read

  have join : Sum.elim (f ∘ i) (f ∘ b) = f ∘ Sum.elim i b := funext (by rintro (_|_) <;> rfl)
  have range : Set.range (Sum.elim i b) = B := by simp [i,b]; exact fun _ h => h.2
  rw [stamp', show ∑ j, t j = shared A (Fin 2) K from (shared_expansion ..).symm,
    join, ← wid_eq p f _ range, bits_two, mul_one] at h
  change p.width (f ∘ c) ≤ wid p f A + (wid p f B - wid p f (A ∩ B)) at h
  rw [wid_eq p f c (by simp [c,a,b])]
  linarith

lemma width_pair (p : LabelPrice K S) (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,LabelPrice.d,Raw.edge_label,LabelPrice.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma wid_laws [Infinite K] (p : LabelPrice K S) (jc : WidthConvex p) (f : E → S) (C : Set E) (hc : Convex ℝ C)
    (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y) :
    DiagonalPriceLawsOn C (wid p f) where
  monotone := wid_mono p f
  submodular := wid_submodular p f
  wire x hx y hy := by
    rw [wid_eq p f (cond · x y) (by ext; simp [or_comm,eq_comm]),
      show f ∘ (cond · x y) = (cond · (f x) (f y)) from funext (by rintro (_|_) <;> rfl),
      width_pair p, hd x hx y hy]
  triangle_le x hx y hy z hz := by
    rw [wid_eq p f ![x,y,z] (by ext; simp [eq_comm]; tauto)]
    rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),
      ← hd x hx y hy, ← hd y hy z hz, ← hd z hz x hx]
    exact Triple.tri p (f ∘ ![x,y,z])
  -- Uses also code/material from Chevron.Pricing (total_convex).
  jointlyConvex := by
    intro P hn h a b ha hb he
    have := hn.to_subtype
    obtain rfl : a = 1-b := by linarith
    rw [wid_image,wid_image,wid_image]
    have both (x : P) := h x.1 x.2
    have mid (x : P) := hc (both x).1 (both x).2 ha hb he
    apply jc _ _ _ _ ⟨hb,by linarith⟩
    intro x
    constructor
    · simp only [Function.comp_apply]
      rw [hd _ (both x).1 _ (mid x), hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hb]
    · simp only [Function.comp_apply]
      rw [hd _ (mid x) _ (both x).2, hd _ (both x).1 _ (both x).2,
        ← AffineMap.lineMap_apply_module, dist_lineMap_right, Real.norm_of_nonneg ha]

end WidthConvex

public theorem WidthConvex.flat [Infinite K] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (p : LabelPrice K S) (jc : WidthConvex p) {C : Set E} (hc : Convex ℝ C)
    (f : E → S) (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (hsc : (s : Set E) ⊆ C) :
    p.width (fun i : s => f i) = W s := by
  rw [W_eq hs]
  exact flatDiagonalLaw (WidthConvex.wid_laws p jc f C hc hd) hc s hs hsc

end OAI.NumberTheory.Transcendence.TensorRate
