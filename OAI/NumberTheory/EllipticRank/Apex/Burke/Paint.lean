/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Route

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Finset

variable {l m n : ℕ} {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

/-- Heights before and after the midpoint. -/
structure Colors (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) where
  before : Fin (m + 1) → Fin (l + 1) → ℤ
  after : Fin (n + 1) → Fin (l + 1) → ℤ
  mid i : before (Fin.last m) i = after 0 i
  origin : before 0 0 = 0
  bDown k : Antitone (before k)
  aDown j : Antitone (after j)
  bNext i : Monotone (fun k => before k i)
  aNext i : Antitone (fun j => after j i)
  bStep (i : Fin l) (k : Fin m)
    : before k.succ i.succ = min (before k.castSucc i.castSucc) (before k.castSucc i.succ + y i k)
  aStep (i : Fin l) (j : Fin n)
    : after j.succ i.succ = min (after j.succ i.castSucc) (after j.castSucc i.succ) - x i j

namespace Colors

variable (c : Colors x y)

def top := c.after 0 0
def bot := c.after (Fin.last n) (Fin.last l)

/-- Color all x capacity units by levels immediately above the height. -/
def mark (i : Fin l) (j : Fin n) (u : ℤ) :=
  c.after j.succ i.succ < u ∧ u ≤ c.after j.succ i.succ + x i j

/-- Level first reached here on this grid row. -/
def node (i : Fin l) (k : Fin m) (u : ℤ) :=
  c.before k.castSucc i.succ < u ∧ u ≤ c.before k.succ i.succ
variable {i i' : Fin l} {j j' : Fin n} {k k' : Fin m} {u : ℤ}

theorem mark_row (h : c.mark i j u) : u ≤ c.after j.castSucc i.succ := by
  have := c.aStep i j; exact h.2.trans (by omega)

theorem mark_col (h : c.mark i j u) : u ≤ c.after j.succ i.castSucc := by
  have := c.aStep i j; exact h.2.trans (by omega)

/-- Marks of one color form a decreasing chain. -/
theorem xchain (h : c.mark i j u) (h' : c.mark i' j' u) (ir : i ≤ i') (jr : j ≤ j')
    : i = i' ∧ j = j' := by
  constructor
  · refine ir.eq_or_lt.resolve_right fun hi => h.1.not_ge ((c.mark_col h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.castSucc from hi)).trans (c.aNext _ (Nat.succ_le_succ jr))
  · refine jr.eq_or_lt.resolve_right fun hj => h.1.not_ge ((c.mark_row h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans (c.aNext _ hj)

theorem ychain (h : c.node i k u) (h' : c.node i' k' u) (ir : i ≤ i') (kr : k' ≤ k)
    : i = i' ∧ k = k' := by
  have e : k' = k := by
    refine kr.eq_or_lt.resolve_right fun hk => h.1.not_ge (h'.2.trans ?_)
    exact (c.bDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans (c.bNext _ hk)
  subst k'
  refine ⟨ir.eq_or_lt.resolve_right (fun hi => h.1.not_ge (h'.2.trans ?_)), rfl⟩
  rw [c.bStep]
  exact (min_le_left ..).trans (c.bDown _ hi)

/-- Positive color reached ⇒ there was a node. -/
theorem hit (hs : 0 < u) {a} (h : u ≤ c.before a i.succ) : ∃ k, c.node i k u := by
  induction a using Fin.induction with
  | zero =>
    rw [← c.origin] at hs
    exact absurd (h.trans (c.bDown _ (Fin.zero_le _))) hs.not_ge
  | succ k ih =>
    rcases lt_or_ge (c.before k.castSucc i.succ) u with hu | hu
    · exact ⟨k, hu, h⟩
    · exact ih hu

/-- Each positive color gives a route. -/
def route (hs : 0 < u) : Route l m n where
  x i j := c.mark i j u
  y i k := c.node i k u
  xchain := c.xchain
  ychain := c.ychain
  closed h le := c.hit hs (h.2.trans (c.bDown _ (Nat.succ_le_succ le)))
  link h :=
    c.hit hs (a := Fin.last m)
      (by rw [c.mid]; exact (c.mark_row h).trans (c.aNext _ (Fin.zero_le _)))

/-- Count the positive levels in (a, b] by clipping both endpoints at zero. -/
private theorem levels (p : ℤ → Prop) (a b : ℤ)
    (hp : ∀ u, p u ↔ a < u ∧ u ≤ b) (hb : b ≤ c.top) :
    (∑ u : ↥(Ioc 0 c.top), if p u then 1 else 0) = b.toNat - a.toNat := by
  have slice : {u ∈ Ioc 0 c.top | p u} = Ioc (max 0 a) b := by
    ext u
    simp only [mem_filter, mem_Ioc, hp]
    omega
  rw [sum_coe_sort _ (fun u => if p u then 1 else 0), sum_boole, Nat.cast_id, slice, Int.card_Ioc]
  omega

/-- The positive part of the interval of marks at a cell. -/
def used (i : Fin l) (j : Fin n) : ℕ :=
  (c.after j.succ i.succ + x i j).toNat - (c.after j.succ i.succ).toNat

/-- The routes for positive levels pack exactly the positive marks. -/
theorem pack_positive : Packs x y (∑ i, ∑ j, c.used i j) := by
  let r (u : ↥(Ioc 0 c.top)) := c.route (mem_Ioc.mp u.property).1
  have marks (i j) : (∑ u, if (r u).x i j then 1 else 0) = c.used i j := by
    refine c.levels (c.mark i j) (c.after j.succ i.succ) (c.after j.succ i.succ + x i j)
      (fun _ => Iff.rfl) ?_
    have bound : c.after j.castSucc i.succ ≤ c.top :=
      (c.aNext _ (Fin.zero_le _)).trans (c.aDown _ (Fin.zero_le _))
    rw [c.aStep]
    omega
  refine ⟨_, inferInstance, r, ?_, ?_, ?_⟩
  · intro i j
    rw [marks, used]
    omega
  · intro i k
    have bound : c.before k.succ i.succ ≤ c.top := by
      unfold top
      rw [← c.mid]
      exact (c.bNext _ (Fin.le_last _)).trans (c.bDown _ (Fin.zero_le _))
    refine (c.levels (c.node i k) (c.before k.castSucc i.succ) (c.before k.succ i.succ)
      (fun _ => Iff.rfl) bound).trans_le ?_
    rw [c.bStep]
    omega
  · rw [Route.sum_marks]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (marks i j).symm

/-- In each lane, unused marks increase the negative part of the height.
These increases telescope to at most the deficit at the bottom right. -/
theorem earned : ∑ i, ∑ j, x i j ≤ bonus x y + (-c.bot).toNat * n := by
  refine le_trans ?_ (Nat.add_le_add_right c.pack_positive.wins _)
  have lanes : (-c.bot).toNat * n = ∑ _ : Fin n, (-c.bot).toNat := by
    simp [mul_comm]
  rw [sum_comm, sum_comm (f := c.used), lanes, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let loss (i) := (-c.after j.succ i).toNat
  have step (i : Fin l) : x i j + loss i.castSucc ≤ c.used i j + loss i.succ := by
    unfold used loss
    rw [c.aStep]
    omega
  have total := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, sum_add_distrib] at total
  have tel := (Fin.sum_univ_castSucc loss).symm.trans (Fin.sum_univ_succ loss)
  have bound : loss (Fin.last l) ≤ (-c.bot).toNat :=
    Int.toNat_le_toNat (neg_le_neg (c.aNext _ (Fin.le_last _)))
  omega

end Colors
end Burke
end OAI.NumberTheory.EllipticRank.Apex
