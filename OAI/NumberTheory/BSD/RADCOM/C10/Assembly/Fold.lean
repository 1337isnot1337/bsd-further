/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Ends
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet
public import Mathlib.Data.Finset.Sum
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Narrow folds

The upper endpoint H is the meet of the starting bound and all upper
endpoints. The lower endpoint is the join of the intersections H ⊓ lᵢ.
We can group independent tensor factors, but this operation need
not be associative for dependent factors.

Folding endpoint pairs is functorial for lattice homomorphisms.
Gluing two families on independent tensor factors gives the box of
the separate folds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Ends
open Finset

variable {L M I J : Type*}

theorem Valid.lo [Preorder L] {a} {e : Ends L} (h : e.Valid a) : e.lo ≤ a := h.le.trans h.hi

theorem Valid.map
    [Preorder L] [Preorder M]
    {a b} {e : Ends L} (h : e.Valid a)
    {f : L → M} (hf : Monotone f) (ha : f a ≤ b)
    : (e.map f).Valid b :=
  ⟨hf h.le, (hf h.hi).trans ha⟩

section
variable [Lattice L] [OrderBot L]

/-- Fold the indexed intervals with upper bound a. -/
def fold (a : L) (s : Finset I) (e : I → Ends L) : Ends L :=
  let H := fmeet a s fun i => (e i).hi
  ⟨s.sup fun i => H ⊓ (e i).lo, H⟩

variable {a b : L} {s : Finset I} {e : I → Ends L}

theorem valid_fold (a : L) (s : Finset I) (e : I → Ends L) : (fold a s e).Valid a where
  le := Finset.sup_le fun _ _ => inf_le_left
  hi := fmeet_le_self ..

theorem fold_lo (a : L) (s : Finset I) (e : I → Ends L)
    : (fold a s e).lo = s.sup fun i => (fold a s e).hi ⊓ (e i).lo := rfl

theorem le_fold_hi : b ≤ (fold a s e).hi ↔ b ≤ a ∧ ∀ i ∈ s, b ≤ (e i).hi :=
  le_fmeet_iff

theorem fold_singleton {i} (h : (e i).Valid a) : fold a {i} e = e i := by
  rw [fold, fmeet_singleton, inf_eq_left.mpr h.hi]
  simp only [sup_singleton, inf_eq_right.mpr h.le]

theorem fold_congr {e' : I → Ends L} (h : ∀ i ∈ s, e i = e' i) : fold a s e = fold a s e' := by
  have hh : (fold a s e).hi = (fold a s e').hi :=
    fmeet_congr fun i hi => congrArg Ends.hi (h i hi)
  refine Ends.ext ?_ hh
  rw [fold_lo, fold_lo, hh]
  exact sup_congr rfl fun i hi => by rw [h i hi]

theorem fold_image [DecidableEq J] (a : L) (s : Finset I) (p : I → J) (f : J → Ends L)
    : fold a (s.image p) f = fold a s (fun i => f (p i)) := by
  simp only [fold, fmeet_image, sup_image, Function.comp_def]

theorem fold_hi_disjSum (a : L) (s : Finset I) (t : Finset J) (e)
    : (fold a (s.disjSum t) e).hi = (fold a s (e <| .inl ·)).hi ⊓ (fold a t (e <| .inr ·)).hi := by
  apply eq_of_forall_le_iff
  simp [le_fold_hi, Sum.forall, and_assoc, and_left_comm]

theorem fold_union_image
    {K : Type*} [DecidableEq K]
    (a : L) (s : Finset I) (t : Finset J) (p : I → K) (q : J → K) (g : K → Ends L)
    : fold a (s.image p ∪ t.image q) g = fold a (s.disjSum t) (Sum.elim (g ∘ p) (g ∘ q)) := by
  have h : s.image p ∪ t.image q = (s.disjSum t).image (Sum.elim p q) := by
    ext
    simp [Sum.exists]
  rw [h, ← Sum.comp_elim]
  exact fold_image ..

theorem map_fold
    [Lattice M] [OrderBot M]
    (he : ∀ i ∈ s, (e i).Valid a)
    (g : L → M) (hbot : g ⊥ = ⊥) (hsup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (hinf : ∀ x y, x ≤ a → y ≤ a → g (x ⊓ y) = g x ⊓ g y)
    : (fold a s e).map g = fold (g a) s (fun i => (e i).map g) := by
  have hh : g (fold a s e).hi = (fold (g a) s (fun i => (e i).map g)).hi :=
    map_fmeet_of_mem g hinf (fun _ _ hx _ => inf_le_left.trans hx) le_rfl
      (f := fun i => (e i).hi) (fun i hi => (he i hi).hi)
  refine Ends.ext ?_ hh
  rw [map_lo, fold_lo, apply_sup_eq_sup_comp g hsup hbot, fold_lo, ← hh]
  exact sup_congr rfl fun i hi => hinf _ _ (valid_fold ..).hi (he i hi).lo

end

open Sheet Ob Cut

variable {G : Sheet} [G.Tensor] [G.Rectangle] {X Y : G.Ob}

theorem Valid.mul {e f : Ends G.Cut} (he : e.Valid X.full) (hf : f.Valid Y.full)
    : (e * f).Valid (X * Y).full where
  hi := mul_le_full he.hi hf.hi
  le := sup_le (mul_le_mul_left he.le _) (mul_le_mul_right hf.le _)

variable [G.PureRects]

theorem fold_mul
    {s : Finset I} {t : Finset J} {e : I → Ends G.Cut} {f : J → Ends G.Cut}
    (he : ∀ i ∈ s, (e i).Valid X.full) (hf : ∀ j ∈ t, (f j).Valid Y.full)
    : fold X.full s e * fold Y.full t f
      = fold (X * Y).full (s.disjSum t)
        (Sum.elim (fun i => (e i).map (· * Y.full)) (fun j => (f j).map (X.full * ·))) := by
  let E := fold X.full s e
  let F := fold Y.full t f
  have hE : E.hi ≤ X.full := (valid_fold ..).hi
  have hF : F.hi ≤ Y.full := (valid_fold ..).hi
  have hl :=
    map_fold he (· * Y.full) (bot_mul_cut _) (sup_mul_cut · · _)
      (fun _ _ hx hy => inf_mul_cut hx hy le_rfl)
  have hr :=
    map_fold hf (X.full * ·) (mul_bot_cut _) (mul_sup_cut _)
      (fun _ _ hx hy => mul_inf_cut le_rfl hx hy)
  let g := Sum.elim (fun i => (e i).map (· * Y.full)) (fun j => (f j).map (X.full * ·))
  have hh : (fold (X * Y).full (s.disjSum t) g).hi = E.hi * F.hi := by
    rw [fold_hi_disjSum, full_mul]
    simp only [g, Sum.elim_inl, Sum.elim_inr, ← hl, ← hr]
    exact exchange hE hF
  symm
  refine Ends.ext ?_ hh
  rw [fold_lo, sup_disjSum, hh, mul_lo, fold_lo, fold_lo, finset_sup_mul, mul_finset_sup]
  refine congrArg₂ (· ⊔ ·) (sup_congr rfl fun i hi => ?_) (sup_congr rfl fun i hi => ?_)
  · simp only [Sum.elim_inl, map_lo]
    rw [mul_inf_mul_cut hE (he i hi).lo hF le_rfl, inf_eq_left.mpr hF]
  · simp only [Sum.elim_inr, map_lo]
    rw [mul_inf_mul_cut hE le_rfl hF (hf i hi).lo, inf_eq_left.mpr hE]

end OAI.NumberTheory.BSD.RADCOM.C10.Ends
