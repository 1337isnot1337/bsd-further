/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Width
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.TensorRate.Triangle
import OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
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
@[expose]
public def WidthConvex (p : LabelPrice K S) : Prop :=
  ∀ {I : Type} [Finite I] [Nonempty I] (f g h : I → S) (t : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1
      → (∀ i, p.d (f i) (h i) = t * p.d (f i) (g i) ∧ p.d (h i) (g i) = (1 - t) * p.d (f i) (g i))
      → p.width h ≤ (1 - t) * p.width f + t * p.width g

namespace WidthConvex

/-- Evaluate via a map f (fixed through the application of flatDiagonalLaw). -/
def wid (p : LabelPrice K S) (f : E → S) (s : Finset E) : ℝ := p.width (fun i : s => f i)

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

/-- A grid with k coordinates and n bits per coordinate has kn bits.
First choose k to absorb the four extra coordinates, then n to cover the fixed cost. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ k : ℕ, ∃ d : ℝ, ∀ n : ℕ, x * ((k:ℝ)*n) ≤ y * ((k:ℝ)*n) + c*(d + 4*n)) : x ≤ y := by
  by_contra! hx
  obtain ⟨k,hk⟩ := exists_nat_gt (4*c / (x-y))
  have hg : 0 < (k:ℝ)*(x-y)-4*c := sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hx)).mp hk)
  obtain ⟨d,hd⟩ := h k
  obtain ⟨n,hn⟩ := exists_nat_gt (c*d / ((k:ℝ)*(x-y)-4*c))
  linarith only [(div_lt_iff₀ hg).mp hn, hd n]

open Copy.LabelMask

/-- Copy a shared label from the intersection to B. Arbitrarily large labels
let the additive cost of the mask disappear after normalization. -/
lemma wid_submodular [Infinite K] (p : LabelPrice K S) (f : E → S) :
    IntersectingSubmodular (wid p f) := by
  intro A B hn
  let i : ↥(A ∩ B : Finset E) → E := Subtype.val
  let a : A → E := Subtype.val
  let b : B → E := Subtype.val
  let ia (k : ↥(A ∩ B : Finset E)) : A := ⟨_,(Finset.mem_inter.mp k.property).1⟩
  let c := Sum.elim a b
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let o : ↥(A ∩ B : Finset E) := Classical.ofNonempty
  rw [wid_eq p f c (by simp [c,a,b])]
  apply homogenize (wid p f B)
  intro k
  let C := (k+1)*(Fintype.card (↥(A ∩ B : Finset E)) * 4 + Fintype.card B * 2)
  refine ⟨(k+2)*Real.logb 2 (2*C+1), fun n => ?_⟩
  let J := Fin k → Fin (2^n)
  let v : J ↪ (Fin k → ℤ) :=
    ⟨fun x d => (x d).val, fun x y he =>
      funext fun d => Fin.ext (Int.ofNat_inj.mp (congrFun he d))⟩
  have hv (j : J) (d) : |v j d| ≤ 2 ^ n := by
    change |((j d).val : ℤ)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (j d).isLt.le
  have chk := check o v (B := ↥B)
  have hP := account (K := K) o v (f ∘ i) (f ∘ b) n hv
  let s := B.image f
  have hi (k) : (f ∘ i) k ∈ s := Finset.mem_image_of_mem f (Finset.mem_inter.mp k.property).2
  have hb (k) : (f ∘ b) k ∈ s := Finset.mem_image_of_mem f k.property
  have : Nonempty s := ⟨⟨_,hi o⟩⟩
  have budget := hP.cost (sites_supp hi hb) p
  have e : wid p f B = p.width (Subtype.val : s → S) := by
    rw [wid_eq p f b (by simp [b])]
    have eq : Set.range (f ∘ b) = Set.range (Subtype.val : s → S) := by
      ext; simp [s,b,Set.range_comp]
    exact le_antisymm (p.width_mono eq.le) (p.width_mono eq.ge)
  rw [← e] at budget
  let mask := Raw.of (sites (f ∘ i) (f ∘ b) J) (fun x => if test o v x then (1:K) else 0)
  have get : ((Raw.label K (f ∘ a) J).obj * mask.obj).Res
      ((Raw.label K (f ∘ c) J).obj * (Raw.label K (f ∘ i) J).obj) := by
    let R := fun z : ((↥A ⊕ ↥B) → J) × (↥(A ∩ B : Finset E) → J) =>
      (z.1 ∘ Sum.inl, fun k => z.1 (.inl (ia k)), z.1 ∘ Sum.inr, z.2)
    change ((Layout.shared (f ∘ a) J).prod (sites (f ∘ i) (f ∘ b) J)).Res
      (tmul (shared A J K) (fun x => if test o v x then (1:K) else 0))
      ((Layout.shared (f ∘ c) J).prod (Layout.shared (f ∘ i) J))
      (tmul (shared _ J K) (shared _ J K))
    have hR : ((Layout.shared (f ∘ c) J).prod (Layout.shared (f ∘ i) J)).Local
        ((Layout.shared (f ∘ a) J).prod (sites (f ∘ i) (f ∘ b) J)) R :=
      fun _ _ _ h => ⟨fun k => h.1 (.inl k), fun k => h.1 (.inl (ia k)), fun k => h.1 (.inr k), h.2⟩
    convert Layout.res_pull (tmul (shared A J K) (fun x => if test o v x then (1:K) else 0)) hR using 1
    funext ⟨z,u⟩
    simp only [tmul_apply, shared, R, Function.comp_apply, ite_mul, one_mul, zero_mul, ← ite_and]
    congr 1
    apply propext
    have aux (h : ∀ k l : A, z (.inl k) = z (.inl l)) :
        (fun k => z (.inl (ia k))) = fun _ => z (.inl (ia o)) := funext fun k => h _ _
    constructor
    · rintro ⟨hz, hu⟩
      refine ⟨fun _ _ => hz _ _, ?_⟩
      rw [aux (fun _ _ => hz _ _), chk]
      exact ⟨fun _ => hz _ _, hu⟩
    · rintro ⟨hz, hm⟩
      rw [aux hz, chk] at hm
      have hall (k) : z k = z (.inl (ia o)) := by
        cases k with
        | inl k => exact hz _ _
        | inr k => exact hm.1 k
      exact ⟨fun k l => (hall k).trans (hall l).symm, hm.2⟩
  have pay := (p.res get).trans ((p.mul_le ..).trans (add_le_add le_rfl budget))
  rw [p.mul (Raw.label_ne _ _ _) (Raw.label_ne _ _ _), p.label, p.label, p.label] at pay
  have ej : bits J = (k:ℝ) * n := by
    rw [bits_fun, Nat.card_fin, bits_eq, Fintype.card_fin]
    simp [Real.logb_pow, Real.logb_self_eq_one]
  rw [ej] at pay
  change _ + wid p f _ * _ ≤ wid p f _ * _ + _ at pay
  dsimp only [C] at *
  linarith only [pay]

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

public theorem WidthConvex.flat
    [Infinite K] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (p : LabelPrice K S) (jc : WidthConvex p)
    {C : Set E} (hc : Convex ℝ C)
    (f : E → S) (hd : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) (hsc : (s : Set E) ⊆ C)
    : p.width (fun i : s => f i) = W s := by
  rw [W_eq hs]
  exact flatDiagonalLaw (WidthConvex.wid_laws p jc f C hc hd) hc s hs hsc

end OAI.NumberTheory.Transcendence.TensorRate
