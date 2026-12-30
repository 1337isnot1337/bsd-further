/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Corner

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

namespace Loft

variable [Fintype ι] {a b : Multiset (Option ι)}

variable (h : Loft D n M)
include h

/-- Keep the same p-multiple and clear the p-free symbols in degree d. -/
lemma clear_rows (hm : m ≤ n) (xm : x ∈ shelf D n M m) (hd : d ≤ n) (hp : Cool D d (p.val • x)) :
    ∃ y ∈ shelf D n M m, p.val • y = p.val • x ∧ Cool D (d+1) y ∧
      ∀ a : Multiset (Option ι), a.card = d → none ∉ a → ink D a y = 0 := by
  let P := {y | y ∈ shelf D n M m ∧ p.val • y = p.val • x}
  let Q (a : Multiset (Option ι)) := d ≤ a.card ∧ none ∉ a
  -- Above degree d, symbols involving p already vanish at leading degree.
  have depth (y) (hy : y ∈ P) (r : ℕ) (hr : d ≤ r)
      (vanish : ∀ b, Q b → r < b.card → ink D b y = 0) : Cool D (r + 1) y := by
    apply h.grade.descend (h.finite_depth (shelf_le hy.1))
    intro b hb hc
    by_cases hn : none ∈ b
    · obtain ⟨b', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at hb hc
      rw [h.grade.peel_p hc b' le_rfl, hy.2]
      exact hp.blank b' (by omega)
    exact vanish b ⟨by omega, hn⟩ hb
  by_contra bad
  have nonzero (y) (hy : y ∈ P) : ∃ a, Q a ∧ ink D a y ≠ 0 := by
    by_contra! zero
    exact bad ⟨y, hy.1, hy.2, depth y hy d le_rfl (fun b hb _ => zero b hb),
      fun b hb hn => zero b ⟨hb.ge, hn⟩⟩
  obtain ⟨a, ⟨da, hn⟩, y, hy, nz, top, low⟩ :=
    minimal_leading_symbol P Q (x := x) ⟨xm, rfl⟩
      (fun _ hy => h.finite_depth (shelf_le hy.1)) nonzero
  have yc := depth y hy a.card da (fun b hb gt => top b hb (beacon_lt gt))
  have py : Cool D n (p.val • y) := by
    rw [hy.2]
    exact hp.mono hd
  have lo := h.grade.corner_bound (shelf_le hy.1).2.2 py hn yc nz
  -- Subtracting a spark cancels the leading coefficient and preserves the lift.
  obtain ⟨z, zm, hz, ez⟩ := h.root lo (h.holds.tint (shelf_le hy.1).1 a)
    ((yc.tint a).mono (by omega))
  have correction : y - z ∈ P := by
    refine ⟨(shelf D n M m).sub_mem hy.1 (shelf_anti hm zm), ?_⟩
    rw [smul_sub, shelf_top zm, sub_zero, hy.2]
  obtain ⟨b, hb, ge, ne⟩ := low _ correction
  apply ne
  rw [map_sub, sub_eq_zero]
  rcases ge.eq_or_lt with e | gt
  · rw [← beacon_inj e, ez]
  · rw [top b hb gt, hz.high gt]

lemma climb (xm : x ∈ M) (hx : Cool D 1 x) (ha : a.card ≤ n) :
    ∃ y ∈ shelf D n M (n - a.card), Spark D a y ∧ ink D a y = x := by
  induction a using Multiset.strongInductionOn with
  | _ a ih =>
    by_cases hn : none ∈ a
    · obtain ⟨a', rfl⟩ := peel_mem hn
      rw [Multiset.card_add, Multiset.card_singleton] at ha ⊢
      obtain ⟨z, zm, zs, ze⟩ := ih a'
        (by rw [add_comm, Multiset.singleton_add]; exact Multiset.lt_cons_self ..) (by omega)
      rw [show n - a'.card = n - (a'.card + 1) + 1 by omega] at zm
      obtain ⟨w, wm, rfl⟩ := shelf_lift zm
      obtain ⟨y, ym, e, hy, vanish⟩ := h.clear_rows (by omega) wm ha zs.cool
      refine ⟨y, ym, ⟨by rwa [Multiset.card_add, Multiset.card_singleton], ?_⟩, ?_⟩
      · intro b hb hne
        rw [Multiset.card_add, Multiset.card_singleton] at hb
        by_cases hp : none ∈ b
        · obtain ⟨b', rfl⟩ := peel_mem hp
          rw [Multiset.card_add, Multiset.card_singleton] at hb
          rw [h.grade.peel_p hy b' (by omega), e]
          exact zs.other (by omega) (fun he => hne (congrArg (· + {none}) he))
        · exact vanish b hb hp
      · rw [h.grade.peel_p hy a' le_rfl, e, ze]
    · obtain ⟨y, ym, ys, ye⟩ := h.root (small_corner hn ha) xm hx
      exact ⟨y, shelf_anti (Nat.sub_le _ _) ym, ys, ye⟩

lemma fire : Fire D n M := by
  intro a ha x xm hx
  obtain ⟨y, ym, ys, ye⟩ := h.climb xm hx ha.le
  exact ⟨y, (shelf_le ym).1, ys, ye⟩

end Loft

end OAI.NumberTheory.RankCircuits.XL.Iw
