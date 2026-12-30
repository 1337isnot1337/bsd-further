/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Thin
public import OAI.NumberTheory.RankCircuits.XL.Iw.Dice
public import Mathlib.Data.Prod.Lex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

/-- A block and two-block symbol. -/
def stud (i : ι) (k : ℕ) : Multiset (Option ι) := Multiset.replicate k (some i)

def knot (i j : ι) (d k : ℕ) : Multiset (Option ι) := stud i k + stud j (d - k)

@[simp] lemma stud_card (i : ι) (k) : (stud i k).card = k := by simp [stud]

lemma stud_add (i : ι) (k u) : stud i (k+u) = stud i k + stud i u :=
  Multiset.replicate_add ..

lemma knot_card (i j : ι) {k} (hk : k ≤ d) : (knot i j d k).card = d := by
  simp [knot, Nat.add_sub_of_le hk]

namespace Thin

variable {t : ℕ} (h : Thin D E t)

include h

/-- Cropping a string. -/
lemma crop (i j : ι) (xe : x ∈ E) (xc : Cool D (d+1) x)
    {r} (fits : n+r ≤ d) :
    ∃ y ∈ E, Cool D (n+1) y ∧
      ∀ k ≤ n, ink D (knot i j n k) y = ink D (knot i j d (k+r)) x := by
  have card := knot_card i j (show r ≤ d-n by omega)
  refine ⟨_, h.holds.tint xe (knot i j (d-n) r),
    (xc.tint _).mono (by rw [card]; omega), ?_⟩
  intro k hk
  have e : knot i j n k + knot i j (d-n) r = knot i j d (k+r) := by
    unfold knot
    rw [show d-(k+r) = (n-k) + (d-n-r) by omega, stud_add, stud_add]
    ac_rfl
  rw [h.grade.fuse xc _ _ (by rw [card, knot_card i j hk]; omega), e]

/-- The first t entries determine every entry with at least 2t places left in both strings. -/
lemma determined (i j : ι)
    (xe : x ∈ E) (xc : Cool D (d + 1) x) (ye : y ∈ E) (yc : Cool D (m + 1) y)
    (start : ∀ q < t, ink D (knot i j d q) x = ink D (knot i j m q) y)
    (r) (hd : r + 2 * t ≤ d) (hm : r + 2 * t ≤ m) :
    ink D (knot i j d r) x = ink D (knot i j m r) y := by
  classical
  by_contra ne
  have differs : ∃ q, ink D (knot i j d q) x ≠ ink D (knot i j m q) y := ⟨r, ne⟩
  let k := Nat.find differs
  have first : ink D (knot i j d k) x ≠ ink D (knot i j m k) y := Nat.find_spec differs
  have agree (q) (hq : q < k) : ink D (knot i j d q) x = ink D (knot i j m q) y :=
    not_not.mp (Nat.find_min differs hq)
  have left : t ≤ k := le_of_not_gt fun lt => first (start k lt)
  have right : k ≤ r := Nat.find_min' differs ne
  -- Place the first difference at each position b < t in each degree t + a < 2t.
  -- Higher degrees vanish by depth. Earlier positions vanish by minimality of k.
  let weight (q : Fin t × Fin t) := toLex (q.1, OrderDual.toDual q.2)
  let test (q : Fin t × Fin t) := ink D (knot i j (t + q.1.val) q.2.val)
  obtain ⟨s, card, mem⟩ := dice (M := E ⊓ chill D (2 * t)) weight test (by
    rintro ⟨a, b⟩
    obtain ⟨v, ve, vc, hv⟩ := h.crop i j xe xc (show t + a.val + (k - b.val) ≤ d by omega)
    obtain ⟨w, we, wc, hw⟩ := h.crop i j ye yc (show t + a.val + (k - b.val) ≤ m by omega)
    refine ⟨v - w, ⟨E.sub_mem ve we, (vc.sub wc).mono (by omega)⟩, ?_, ?_⟩
    · change ink D (knot i j (t + a.val) b.val) (v - w) ≠ 0
      rw [map_sub, hv b.val (by omega), hw b.val (by omega),
        Nat.add_sub_of_le (show b.val ≤ k by omega), ne_eq, sub_eq_zero]
      exact first
    rintro ⟨a', b'⟩ le different
    change ink D (knot i j (t + a'.val) b'.val) (v - w) = 0
    have order : a < a' ∨ a = a' ∧ b' ≤ b := Prod.Lex.toLex_le_toLex.mp le
    obtain higher | ⟨rfl, earlier⟩ := order
    · apply (vc.sub wc).blank
      rw [knot_card i j (by omega)]
      omega
    have lt : b' < b := earlier.lt_of_ne fun eq => different (by rw [eq])
    rw [map_sub, hv b'.val (by omega), hw b'.val (by omega), sub_eq_zero]
    exact agree _ (by omega))
  simpa [card] using h.small s mem

omit h in
lemma echo [Finite κ] (f : ℕ → κ) (m : ℕ) :
    ∃ r k, r+m < k ∧ f r = f (r+k) := by
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  rw [Set.infinite_coe_iff] at hc
  obtain ⟨r, hr⟩ := hc.nonempty
  obtain ⟨s, hs, gt⟩ := hc.exists_gt (r+r+m)
  refine ⟨r, s-r, by omega, ?_⟩
  rw [Nat.add_sub_of_le (show r ≤ s by omega)]
  exact (show f r = c from hr).trans (show f s = c from hs).symm

lemma repeat_at [Finite ι] :
    ∃ r k, r+2*t < k ∧ ∀ i j d, r+k+2*t ≤ d → ∀ x ∈ E, Cool D (d+1) x →
      ink D (knot i j d r) x = ink D (knot i j d (r+k)) x := by
  let A : Set H := {x | x ∈ E ∧ Cool D 1 x}
  have : Finite A := Set.finite_coe_iff.mpr (h.finite 1)
  let hue (r : ℕ) (i j : ι) (a : Fin t → A) (b : A) :=
    ∃ d, r+2*t ≤ d ∧ ∃ x ∈ E, Cool D (d+1) x ∧
      (∀ q : Fin t, ink D (knot i j d q.val) x = (a q).val) ∧
      ink D (knot i j d r) x = b.val
  obtain ⟨r, k, hk, e⟩ := echo hue (2*t)
  refine ⟨r, k, hk, ?_⟩
  intro i j d hd x xe xc
  let bead (q) (hq : q ≤ d) : A :=
    ⟨ink D (knot i j d q) x, h.holds.tint xe _,
      (xc.tint _).mono (by rw [knot_card i j hq]; omega)⟩
  have test : hue r i j (fun q => bead q.val (by omega)) (bead r (by omega)) :=
    ⟨d, by omega, x, xe, xc, fun _ => rfl, rfl⟩
  rw [e] at test
  obtain ⟨n, hn, y, ye, yc, start, he⟩ := test
  exact he.symm.trans (h.determined i j ye yc xe xc (fun q hq => start ⟨q,hq⟩) _ hn hd)

end Thin

/-- A common block width at which X²Y = XY². -/
def Locked (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (k : ℕ) : Prop :=
  ∀ x ∈ E,
    Cool D (3 * k + 1) x
      → ∀ i j, ink D (stud i k + stud i k + stud j k) x = ink D (stud i k + stud j k + stud j k) x

lemma Thin.lock [Finite ι] {t : ℕ} (h : Thin D E t) :
    ∃ k, 0 < k ∧ Locked D E k := by
  obtain ⟨r, k, hk, e⟩ := h.repeat_at
  refine ⟨k, by omega, ?_⟩
  intro x xe xc i j
  obtain ⟨y, ye, yc, hy⟩ := h.crop i j xe xc
    (show r+k+2*t + (k-r) ≤ 3*k by omega)
  have eq := e i j _ le_rfl y ye yc
  rw [hy r (by omega), hy (r+k) (by omega), show r+(k-r) = k by omega,
    show r+k+(k-r) = k+k by omega, knot, knot,
    show 3*k-k = k+k by omega, show 3*k-(k+k) = k by omega,
    stud_add, stud_add, ← add_assoc] at eq
  exact eq.symm

end OAI.NumberTheory.RankCircuits.XL.Iw
