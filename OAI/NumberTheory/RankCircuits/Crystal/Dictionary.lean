/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Pole

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
open Multiset

namespace Sheet
variable {s : Sheet} {A B : s.Basket} {a b : s.Pole} {f g : s.G → ℂ}

def word (s : Sheet) (a : s.Pole) (i j : ℕ) : s.G → ℂ := s.X a ^ i * s.Y a ^ j

private theorem coin {d : ℕ} (hd : 2 ≤ d) : ∃ i j, 2 * i + 3 * j = d ∧ j ≤ 1 :=
  ⟨d / 2 - d % 2, d % 2, by omega, by omega⟩

variable [Clean s]

theorem word_peak (a : s.Pole) (i j : ℕ) : Peak (replicate (2 * i + 3 * j) a) a (s.word a i j) := by
  rw [mul_comm 2, mul_comm 3, replicate_add, ← nsmul_replicate, ← nsmul_replicate]
  exact ((Clean.x a).pow i).mul ((Clean.y a).pow j)

private theorem zeta_peak (ha : a ∉ A) (hb : b ∈ A) :
    Peak (a ::ₘ A) a (s.η a - s.η b) := by
  obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [mem_cons, not_or] at ha
  simpa using (Clean.zeta a b ha.1).inflate ha.2

/-- Use a zeta difference at a simple pole and a monomial at a repeated pole. -/
private theorem exists_peak_with (a : s.Pole) (h : A ≠ 0) {P : (s.G → ℂ) → Prop}
    (zeta : ∀ b ∈ A, P (s.η a - s.η b))
    (mon : ∀ i j, 2 ≤ 2 * i + 3 * j → replicate (2 * i + 3 * j) a ≤ a ::ₘ A →
      j ≤ 1 → P (s.word a i j)) :
    ∃ g, Peak (a ::ₘ A) a g ∧ P g := by
  classical
  by_cases ha : a ∈ A
  · let D := a ::ₘ A
    have repeated : 2 ≤ count a D := by
      simpa only [D, count_cons_self] using Nat.add_le_add_right (count_pos.mpr ha) 1
    obtain ⟨i, j, e, hj⟩ := coin repeated
    have le : replicate (2 * i + 3 * j) a ≤ D := le_count_iff_replicate_le.mp e.le
    obtain ⟨C, hC⟩ := exists_add_of_le le
    refine ⟨_, ?_, mon i j (repeated.trans e.ge) le hj⟩
    change Peak D a _
    rw [hC] at e ⊢
    exact (word_peak ..).inflate (count_eq_zero.mp (by simpa using e))
  obtain ⟨b, hb⟩ := exists_mem_of_ne_zero h
  exact ⟨_, zeta_peak ha hb, zeta b hb⟩

theorem exists_peak (a : s.Pole) (h : A ≠ 0) : ∃ g, Peak (a ::ₘ A) a g := by
  obtain ⟨g, hg, _⟩ := exists_peak_with a h (P := fun _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
  exact ⟨g, hg⟩

/-- Prove a property closed under integral linear combinations by peeling one pole
at a time. All generators are tested against the original basket. -/
theorem Mild.induction (hf : Mild A f) (d : card A < s.M ^ 2) {P : (s.G → ℂ) → Prop}
    (one : P 1)
    (add : ∀ {u v}, P u → P v → P (u + v))
    (smul : ∀ {u c}, P u → s.p.B 0 c → P (c • u))
    (zeta : ∀ {a b}, a ∈ A → b ∈ A → P (s.η a - s.η b))
    (mon : ∀ {a i j}, 2 ≤ 2 * i + 3 * j → replicate (2 * i + 3 * j) a ≤ A →
      j ≤ 1 → P (s.word a i j)) :
    P f := by
  suffices ∀ B ≤ A, ∀ {u}, Mild B u → P u from this A le_rfl hf
  intro B
  induction B using Multiset.induction_on with
  | empty =>
    intro _ u hu
    rw [show u = u 0 • (1 : s.G → ℂ) from funext fun t => (hu.mer.const t 0).trans (mul_one _).symm]
    exact smul one (hu.bd 0)
  | @cons a B ih =>
    intro le u hu
    have sub := (le_cons_self B a).trans le
    rcases eq_or_ne B 0 with rfl | h
    · exact ih sub ⟨hu.mer.single, hu.bd⟩
    have ha := mem_of_le le (mem_cons_self a B)
    obtain ⟨g, hg, pg⟩ := exists_peak_with a h (P := P)
      (fun _ hb => zeta ha (mem_of_le sub hb))
      (fun _ _ repeated bound hj => mon repeated (bound.trans le) hj)
    obtain ⟨c, hc, m⟩ := hu.peel hg ((card_le_card le).trans_lt d)
    simpa using add (ih sub m) (smul pg hc)

/-- Dictionary at a single pole (the usual monomial basis). -/
theorem Mild.word_hull {d} (hf : Mild (replicate d a) f) (hd : d < s.M ^ 2)
    : Hull s.p (fun u => ∃ i j, 2 * i + 3 * j ≤ d ∧ j ≤ 1 ∧ u = s.word a i j) f := by
  refine hf.induction (by simpa) (.basic ⟨0, 0, by simp, by decide, by simp [word]⟩)
    Hull.add Hull.smul ?_ ?_
  · intro x y hx hy
    rw [eq_of_mem_replicate hx, eq_of_mem_replicate hy, sub_self]
    exact .zero
  · intro b i j repeated le hj
    have hb := mem_of_le le (mem_replicate.mpr ⟨by omega, rfl⟩)
    obtain rfl := eq_of_mem_replicate hb
    exact .basic ⟨i, j, (replicate_le_replicate _).mp le, hj, rfl⟩

/-- Simple-pole dictionary. -/
theorem Mild.simple (hf : Mild A f) (hd : card A < s.M ^ 2) (nd : A.Nodup)
    : Hull s.p (fun u => u = 1 ∨ ∃ a ∈ A, ∃ b ∈ A, u = s.η a - s.η b) f := by
  classical
  refine hf.induction hd (.basic (.inl rfl)) Hull.add Hull.smul ?_ ?_
  · exact fun ha hb => .basic (.inr ⟨_, ha, _, hb, rfl⟩)
  · intro a i j repeated le _
    have := (le_count_iff_replicate_le.mpr le).trans (nodup_iff_count_le_one.mp nd _)
    omega

variable {n : ℕ}

theorem Mild.separate
    (hf : Mild (A + B) f) (aA : a ∈ A) (bB : b ∈ B) (disj : Disjoint A B)
    (d : card (A + B) < s.M ^ 2)
    : ∃ u c, Mild A u ∧ s.p.B 0 c ∧ Mild B (f - u - c • (s.η a - s.η b)) := by
  obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem aA
  clear aA
  induction C using Multiset.induction_on generalizing f with
  | empty =>
    have ab := (Multiset.disjoint_cons_left.mp disj).1
    rw [cons_add, zero_add] at hf d
    obtain ⟨c, h, k⟩ := hf.peel (zeta_peak ab bB) d
    exact ⟨0, c, mild_zero, h, by simpa⟩
  | @cons x C ih =>
    rw [cons_swap a x] at hf d disj ⊢
    rw [cons_add] at hf d
    obtain ⟨hx, h⟩ := Multiset.disjoint_cons_left.mp disj
    obtain ⟨g, hg⟩ := exists_peak x (A := a ::ₘ C) (by simp)
    have k := hg.inflate hx
    rw [cons_add] at k
    obtain ⟨r, hr, sm⟩ := hf.peel k d
    obtain ⟨u, c, mu, bc, rest⟩ := ih sm h (lt_trans (by simp) d)
    exact ⟨_, c, (hg.mild.smul hr).add (mu.inflate (le_cons_self _ _)), bc, by rwa [← sub_sub]⟩

theorem Approx.separate
    (hf : Approx n (A + B) f) (aA : a ∈ A) (bB : b ∈ B) (disj : Disjoint A B)
    (d : card (A + B) < s.M ^ 2)
    : ∃ u c, Mild A u ∧ s.p.B 0 c ∧ Approx n B (f - u - c • (s.η a - s.η b)) :=
  let ⟨_, h, v⟩ := hf
  let ⟨_, _, hu, bc, m⟩ := h.separate aA bB disj d
  ⟨_, _, hu, bc, _, m, fun t => ((v t).sub (.refl _)).sub (.refl _)⟩

theorem Approx.chop
    {C} (hf : Approx n (C + A) f)
    (hg : Approx n B f) (disj : Disjoint C B) (d : card (C + A) + card B < s.M ^ 2)
    : Approx n A f := by
  induction C using Multiset.induction_on with
  | empty => simpa using hf
  | @cons a C ih =>
    obtain ⟨ha, h⟩ := Multiset.disjoint_cons_left.mp disj
    rw [cons_add] at hf d
    refine ih ?_ h (lt_trans (by simp) d)
    rcases ne_or_eq (C + A) 0 with e | e
    · obtain ⟨g, k⟩ := exists_peak a e
      exact hf.peel k hg ha d
    · rw [e] at hf ⊢
      obtain ⟨g, m, v⟩ := hf
      exact ⟨_, ⟨m.mer.single, m.bd⟩, v⟩

end Sheet
end OAI.NumberTheory.RankCircuits.Crystal
