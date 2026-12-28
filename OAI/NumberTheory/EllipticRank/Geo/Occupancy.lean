/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Geo.Freq
import Mathlib.Data.Finset.Fin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Finset Housing Apex
open scoped Classical

theorem fin_occ {n : ℕ} {l u : ℝ} (h : l ≤ u) :
    let x := n * freq (fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u)
    x ≤ u-l+1 ∧ (-1 < l → u < n → u-l-1 ≤ x) := by
  dsimp only
  -- Clip the integer interval to the available indices before counting.
  let s := Ico ⌈l⌉.toNat (min n (⌊u⌋ + 1).toNat)
  have bound (i) (hi : i ∈ s) : i < n := (lt_min_iff.mp (mem_Ico.mp hi).2).1
  let P := fun i : Fin n => l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u
  have e : univ.filter P = s.attachFin bound := by
    ext i
    simp only [mem_filter, mem_univ, true_and, P, mem_attachFin, s, mem_Ico]
    rw [← Int.cast_natCast, ← Int.ceil_le, ← Int.le_floor]
    omega
  have hc := card_mul_freq P
  rw [Fintype.card_fin, Fintype.card_subtype, e, card_attachFin] at hc
  rw [hc]
  unfold s
  rw [Nat.card_Ico]
  have count : |((⌊u⌋ + 1 - ⌈l⌉).toNat : ℝ) - (u-l)| ≤ 1 := by cash only [h]
  constructor
  · have cut : min n (⌊u⌋ + 1).toNat - ⌈l⌉.toNat ≤ (⌊u⌋ + 1 - ⌈l⌉).toNat := by omega
    cash only [count,cut]
  · intro hl hu
    have left : 0 ≤ ⌈l⌉ := by cash only [hl]
    have right : ⌊u⌋ < (n : ℤ) := by cash only [hu]
    rw [show min n (⌊u⌋ + 1).toNat - ⌈l⌉.toNat = (⌊u⌋ + 1 - ⌈l⌉).toNat by omega]
    cash only [count]

variable {n d : ℕ} {w s e : ℝ}

theorem knot_occ (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (x : ℝ) :
    let f := freq (fun i : Fin n => |knot w i - x| ≤ s/2)
    f ≤ s/w + 1/n ∧ (|x| + s/2 ≤ w/2 → s/w - 1/n ≤ f) := by
  let l := (x - s/2 + w/2) * (n/w) - 1/2
  let u := (x + s/2 + w/2) * (n/w) - 1/2
  have m : l ≤ u := by cash unfold [l,u]
  have len : u - l = s/w*n := by dsimp [l,u]; ring
  have a (i : Fin n) :
      |knot w i - x| ≤ s/2 ↔ l ≤ (i.val : ℝ) ∧ (i.val : ℝ) ≤ u := by
    have p : 0 < (n : ℝ) := by positivity
    unfold knot l u
    rw [abs_le]
    field_simp
    constructor <;> rintro ⟨al,au⟩ <;> constructor <;> linarith only [al,au]
  rw [freq_congr a]
  obtain ⟨b,c⟩ := fin_occ (n := n) m
  rw [len] at b c
  constructor
  · cash only [hn,b]
  · intro h
    cash only [hn,c (by cash only [hn,hw,h] unfold [l]) (by cash only [hn,hw,h] unfold [u])]

abbrev Pad (d n : ℕ) := Fin d → Fin n

theorem card_pad : Fintype.card (Pad d n) = n^d := by simp [Pad]

theorem knotOccUp (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he : 1/(n:ℝ) ≤ e * (s/w))
    (x : Fin d → ℝ) :
    Up (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  refine ((Up.of_linear (by positivity : 0 ≤ s/w + 1/n) (by positivity : 0 ≤ s/w)
    (by linarith only [he] : _ ≤ (1+e)*_)).pow d).of_left (freq_nonneg _) ?_
  have k : ∀ j, freq (Q j) ≤ s/w + 1/n := fun j => (knot_occ hn hw hs (x j)).1
  rw [freq_pi Q]
  simpa using prod_le_prod₀ (s := univ) (fun j _ => freq_nonneg (Q j)) (fun j _ => k j)

theorem knotOccClose (hn : 0 < n) (hw : 0 < w) (hs : 0 ≤ s) (he₀ : 0 ≤ e) (he₁ : e ≤ 1)
    (he : 1/(n:ℝ) ≤ e/2 * (s/w)) {x : Fin d → ℝ} (hx : ∀ j, |x j| + s/2 ≤ w/2) :
    Close (d*e) (freq (fun i : Pad d n => ∀ j, |knot w (i j) - x j| ≤ s/2)) ((s/w)^d) := by
  refine ⟨knotOccUp hn hw hs (by cash) x, ?_⟩
  let Q := fun j (i : Fin n) => |knot w i - x j| ≤ s/2
  have c : Close e (s/w - 1/n) (s/w) :=
    Close.of_abs (by positivity) he₀ he₁ (by cash)
  refine (c.down.pow d).trans_le ?_
  rw [freq_pi Q]
  have k : ∀ j, s/w - 1/n ≤ freq (Q j) := fun j => (knot_occ hn hw hs _).2 (hx j)
  simpa using prod_le_prod₀ (s := univ) (fun _ _ => c.up.left) (fun j _ => k j)

theorem knot_bound (hw : 0 < w) (i : Fin n) : |knot w i| ≤ w/2 :=
  (le_add_of_nonneg_right (by positivity)).trans (abs_knot_add hw i)

theorem knot_mul (a w : ℝ) (i : Fin n) : knot (a*w) i = a*knot w i := by
  unfold knot; ring

theorem knot_gap (hw : 0 < w) {i j : Fin n} (h : i < j) :
    knot w i + w/n ≤ knot w j := by
  cash only [hw, show i.val < j.val from h] unfold [knot]

theorem knot_mono (hw : 0 < w) : Monotone (@knot w n) := by
  intro i j h
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  cash only [knot_gap hw lt, hw]

end OAI.NumberTheory.EllipticRank.Geo
