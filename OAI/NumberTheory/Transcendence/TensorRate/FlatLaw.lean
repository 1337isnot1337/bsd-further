/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Width
public import OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
import OAI.NumberTheory.Transcendence.TensorRate.Triangle
import OAI.NumberTheory.Transcendence.TensorRate.Copy.LabelMask
import OAI.NumberTheory.Transcendence.TensorRate.FlatLimit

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

/-- Evaluate via a map f. -/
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
First choose k to absorb the two extra coordinates, then n to cover the fixed cost. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ k : ℕ, ∃ d : ℝ, ∀ n : ℕ, x * ((k : ℝ) * n) ≤ y * ((k : ℝ) * n) + c * (d + 2 * n)) : x ≤ y := by
  by_contra! hx
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * c / (x-y))
  have hg : 0 < (k : ℝ) * (x-y)-2 * c := sub_pos.mpr ((div_lt_iff₀ (sub_pos.mpr hx)).mp hk)
  obtain ⟨d, hd⟩ := h k
  obtain ⟨n, hn⟩ := exists_nat_gt (c * d / ((k : ℝ) * (x-y)-2 * c))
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
  let ia (k : ↥(A ∩ B : Finset E)) : A := ⟨_, (Finset.mem_inter.mp k.property).1⟩
  let c := Sum.elim a b
  have := hn.to_subtype
  have := (hn.mono Finset.inter_subset_left).to_subtype
  let o : ↥(A ∩ B : Finset E) := Classical.ofNonempty
  rw [wid_eq p f c (by simp [c, a, b])]
  apply homogenize (wid p f B)
  intro k
  let I := ↥(A ∩ B : Finset E)
  refine ⟨bits (Supply I (↥B) k 1), fun n => ?_⟩
  let J := Code k (2 ^ n)
  have : Nonempty (↥B) := (hn.mono Finset.inter_subset_right).to_subtype
  have sub : Set.range (f ∘ i) ⊆ Set.range (f ∘ b) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, (Finset.mem_inter.mp t.property).2⟩, rfl⟩
  obtain ⟨M, source, chk⟩ := supply K (f ∘ i) (f ∘ b) sub o k (show 0 < 2 ^ n by positivity)
  let mask := Raw.of (sites (f ∘ i) (f ∘ b) J) M
  have get : ((Raw.label K (f ∘ a) J).obj * mask.obj).Res
      ((Raw.label K (f ∘ c) J).obj * (Raw.label K (f ∘ i) J).obj) := by
    let R := fun z : ((↥A ⊕ ↥B) → J) × (↥(A ∩ B : Finset E) → J) =>
      (z.1 ∘ Sum.inl, fun k => z.1 (.inl (ia k)), z.1 ∘ Sum.inr, z.2)
    change ((Layout.shared (f ∘ a) J).prod (sites (f ∘ i) (f ∘ b) J)).Res
      (tmul (shared A J K) M)
      ((Layout.shared (f ∘ c) J).prod (Layout.shared (f ∘ i) J))
      (tmul (shared _ J K) (shared _ J K))
    have hR : ((Layout.shared (f ∘ c) J).prod (Layout.shared (f ∘ i) J)).Local
        ((Layout.shared (f ∘ a) J).prod (sites (f ∘ i) (f ∘ b) J)) R :=
      fun _ _ _ h => ⟨fun k => h.1 (.inl k), fun k => h.1 (.inl (ia k)), fun k => h.1 (.inr k), h.2⟩
    convert Layout.res_pull (tmul (shared A J K) M) hR using 1
    funext ⟨z, u⟩
    have aux (h : ∀ k l : A, z (.inl k) = z (.inl l)) :
        (fun k => z (.inl (ia k))) = fun _ => z (.inl (ia o)) := funext fun k => h _ _
    simp only [tmul_apply, shared, R, Function.comp_apply]
    by_cases h : ∀ k l : A, z (.inl k) = z (.inl l)
    · rw [ite_eq_left h, one_mul, aux h, chk]
      have e : (∀ j, z (.inr j) = z (.inl (ia o))) ↔ ∀ i j, z i = z j := by
        refine ⟨fun hj => ?_, fun hz j => hz _ _⟩
        have all (k) : z k = z (.inl (ia o)) := by
          cases k with
          | inl i => exact h _ _
          | inr j => exact hj j
        exact fun i j => (all i).trans (all j).symm
      simp only [Function.comp_apply, e, ite_mul, zero_mul, one_mul, ← ite_and]
      congr 1
    · have ne : ¬∀ i j, z i = z j := fun e => h fun _ _ => e _ _
      rw [ite_eq_right ne, ite_eq_right h, zero_mul, zero_mul]
  have := supply_nonempty I (↥B) k (show 0 < 2 ^ n by positivity)
  have budget := p.res source
  rw [p.label, bits_supply] at budget
  have pay := (p.res get).trans ((p.mul_le ..).trans (add_le_add le_rfl budget))
  rw [p.mul (Raw.label_ne _ _ _) (Raw.label_ne _ _ _), p.label, p.label, p.label] at pay
  have ej : bits J = (k : ℝ) * n := by
    rw [bits_fun, Nat.card_fin, bits_eq, Fintype.card_fin]
    simp [Real.logb_pow, Real.logb_self_eq_one]
  rw [ej] at pay
  change _ + wid p f _ * _ ≤ wid p f _ * _ + wid p f B * _ at pay
  linarith only [pay]

lemma width_pair (p : LabelPrice K S) (a b : S) : p.width (cond · a b) = p.d a b := by
  rw [p.d_symm,LabelPrice.d,Raw.edge_label,LabelPrice.width,
    show (cond · a b) = (fun i : Bool => if i then a else b)
      from funext fun i => by cases i <;> rfl]

end WidthConvex

open WidthConvex in
/-- On a Euclidean flat the distance law and joint convexity determine label widths. -/
public theorem WidthConvex.flat_of_dist
    [Infinite K] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : LabelPrice K E) (jc : WidthConvex p) (hd : ∀ x y, p.d x y = dist x y)
    {s : Finset E} (hs : s.Nonempty) :
    p.width (Subtype.val : s → E) = width s := by
  refine flatLaw_of_triangle_le (wid p id) ?_ (fun _ _ _ h => wid_mono p id h)
    (wid_submodular p id) ?_ ?_ s hs
  · -- Uses also code/material from Chevron.Pricing (total_convex).
    intro P hn a b ha hb he
    have := hn.to_subtype
    obtain rfl : a = 1 - b := by linarith
    rw [wid_image, wid_image, wid_image]
    apply jc _ _ _ _ ⟨hb, by linarith⟩
    intro x
    simp only [Function.comp_apply, id_eq, hd, ← AffineMap.lineMap_apply_module,
      dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      and_self]
  · intro x y
    have range : Set.range (cond · x y) = (↑({x, y} : Finset E) : Set E) := by
      ext
      simp [or_comm, eq_comm]
    apply le_of_eq
    rw [wid_eq p id _ range, Function.id_comp, width_pair p, hd]
  · intro x y z
    have range : Set.range ![x, y, z] = (↑({x, y, z} : Finset E) : Set E) := by
      ext
      simp [eq_comm]
      tauto
    rw [wid_eq p id _ range]
    rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← hd x y, ← hd y z, ← hd z x]
    exact Triple.tri p ![x, y, z]

/-- Compatibility with callers that already supply homogeneity on labels. -/
public theorem WidthConvex.flat
    [Infinite K] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : LabelPrice K E) (jc : WidthConvex p) (hd : ∀ x y, p.d x y = dist x y)
    (hom : ∀ s : Finset E, s.Nonempty → ∀ t : ℝ, 0 < t →
      p.width (fun i : s => t • i.val) = t * p.width (Subtype.val : s → E))
    {s : Finset E} (hs : s.Nonempty) :
    p.width (Subtype.val : s → E) = width s := by
  clear hom
  exact WidthConvex.flat_of_dist p jc hd hs

end OAI.NumberTheory.Transcendence.TensorRate
