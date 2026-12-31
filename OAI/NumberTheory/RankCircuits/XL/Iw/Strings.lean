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

/-- For some degree from t to 2t - 1, vanishing before a position b < t
forces vanishing at b on every string of that degree in E. -/
lemma forced_entry (i j : ι) :
    ∃ a b : Fin t, ∀ x ∈ E, Cool D (t + a.val + 1) x →
      (∀ q < b.val, ink D (knot i j (t + a.val) q) x = 0) →
      ink D (knot i j (t + a.val) b.val) x = 0 := by
  by_contra! free
  -- Otherwise each of the t² positions has its own witness. Higher degrees
  -- vanish by depth and earlier positions in the same degree vanish by choice.
  let weight (q : Fin t × Fin t) := toLex (q.1, OrderDual.toDual q.2)
  let test (q : Fin t × Fin t) := ink D (knot i j (t + q.1.val) q.2.val)
  obtain ⟨s, card, mem⟩ := dice (M := E ⊓ chill D (2 * t)) weight test (by
    rintro ⟨a, b⟩
    obtain ⟨x, xe, xc, zero, ne⟩ := free a b
    refine ⟨x, ⟨xe, xc.mono (by omega)⟩, ne, ?_⟩
    rintro ⟨a', b'⟩ le different
    change ink D (knot i j (t + a'.val) b'.val) x = 0
    have order : a < a' ∨ a = a' ∧ b' ≤ b := Prod.Lex.toLex_le_toLex.mp le
    obtain higher | ⟨rfl, earlier⟩ := order
    · apply xc.blank
      rw [knot_card i j (by omega)]
      omega
    · have lt : b' < b := earlier.lt_of_ne fun eq => different (by rw [eq])
      exact zero b'.val lt)
  simpa [card] using h.small s mem

/-- Equal windows of length t give equal later entries as long as
at least 2t positions remain after each entry. -/
lemma determined (i j : ι)
    (xe : x ∈ E) (xc : Cool D (d + 1) x) (ye : y ∈ E) (yc : Cool D (m + 1) y)
    (u v : ℕ)
    (start : ∀ q < t, ink D (knot i j d (q + u)) x = ink D (knot i j m (q + v)) y)
    (r) (hd : r + u + 2 * t ≤ d) (hm : r + v + 2 * t ≤ m) :
    ink D (knot i j d (r + u)) x = ink D (knot i j m (r + v)) y := by
  obtain ⟨a, b, force⟩ := h.forced_entry i j
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < t
    · exact start r small
    -- Align position b with offset r and apply the rule to the difference.
    obtain ⟨z, ze, zc, hz⟩ := h.crop i j xe xc (show t + a.val + (r - b.val + u) ≤ d by omega)
    obtain ⟨w, we, wc, hw⟩ := h.crop i j ye yc (show t + a.val + (r - b.val + v) ≤ m by omega)
    have agree (q) (hq : q < b.val) : ink D (knot i j (t + a.val) q) (z - w) = 0 := by
      rw [map_sub, hz q (by omega), hw q (by omega), sub_eq_zero,
        ← Nat.add_assoc q, ← Nat.add_assoc q]
      exact ih _ (by omega) (by omega) (by omega)
    have eq := force _ (E.sub_mem ze we) (zc.sub wc) agree
    rwa [map_sub, hz b.val (by omega), hw b.val (by omega), sub_eq_zero,
      ← Nat.add_assoc b.val, ← Nat.add_assoc b.val,
      Nat.add_sub_of_le (show b.val ≤ r by omega)] at eq

omit h in
lemma repeated_window [Fintype κ] (f : Fin (Fintype.card κ + 1) → κ) :
    ∃ r s, r < s ∧ f r = f s := by
  obtain ⟨r, s, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases ne.lt_or_gt with lt | gt
  · exact ⟨r, s, lt, eq⟩
  · exact ⟨s, r, gt, eq.symm⟩

/-- A common period after an initial segment, up to 2t places from the end. -/
lemma repeat_at :
    ∃ N k, N + 2 * t < k ∧ ∀ i j d, ∀ x ∈ E, Cool D (d + 1) x →
      ∀ u, N ≤ u → u + k + 2 * t ≤ d →
        ink D (knot i j d u) x = ink D (knot i j d (u + k)) x := by
  classical
  let A := {x : H // x ∈ E ∧ Cool D 1 x}
  letI : Fintype A := (h.finite 1).fintype
  let N := Fintype.card (Fin t → A)
  -- A repeated window gives a period at most N. Every such period divides k.
  let k := (N + 2 * t + 1).factorial
  refine ⟨N, k, Nat.self_le_factorial (N + 2 * t + 1), ?_⟩
  intro i j d x xe xc u hu hd
  let entry (q : ℕ) := ink D (knot i j d q) x
  let window (r : Fin (N + 1)) (q : Fin t) : A :=
    ⟨entry (q.val + r.val), h.holds.tint xe _,
      (xc.tint _).mono (by
        rw [knot_card i j (by omega)]
        omega)⟩
  obtain ⟨r, s, lt, same⟩ := repeated_window window
  have hs : s.val ≤ N := Nat.le_of_lt_succ s.isLt
  let gap := s.val - r.val
  have step (q : ℕ) (hq : u ≤ q) (endq : q + gap ≤ u + k) : entry q = entry (q + gap) := by
    have eq := h.determined i j xe xc xe xc r.val s.val
      (fun a ha => congrArg Subtype.val (congrFun same ⟨a, ha⟩)) (q - r.val)
      (by omega) (by omega)
    rwa [Nat.sub_add_cancel (show r.val ≤ q by omega),
      show q - r.val + s.val = q + gap by omega] at eq
  have iterate (l : ℕ) (hl : gap * l ≤ k) : entry u = entry (u + gap * l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ] at hl ⊢
      rw [← Nat.add_assoc]
      exact (ih (by omega)).trans (step _ (by omega) (by omega))
  obtain ⟨l, hl⟩ : gap ∣ k := Nat.dvd_factorial (n := N + 2 * t + 1) (by omega) (by omega)
  simpa only [← hl] using iterate l hl.ge

end Thin

/-- A common block width at which X²Y = XY². -/
def Locked (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (k : ℕ) : Prop :=
  ∀ x ∈ E,
    Cool D (3 * k + 1) x
      → ∀ i j, ink D (stud i k + stud i k + stud j k) x = ink D (stud i k + stud j k + stud j k) x

lemma Thin.lock {t : ℕ} (h : Thin D E t) :
    ∃ k, 0 < k ∧ Locked D E k := by
  obtain ⟨N, k, hk, e⟩ := h.repeat_at
  refine ⟨k, by omega, ?_⟩
  intro x xe xc i j
  have eq := e i j _ x xe xc k (by omega) (by omega)
  rw [knot, knot, show 3 * k - k = k + k by omega, show 3 * k - (k + k) = k by omega,
    stud_add, stud_add, ← add_assoc] at eq
  exact eq.symm

end OAI.NumberTheory.RankCircuits.XL.Iw
