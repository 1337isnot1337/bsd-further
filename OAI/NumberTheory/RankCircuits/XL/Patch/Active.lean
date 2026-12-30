/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Tag
import OAI.NumberTheory.RankCircuits.XL.Patch.Tiny

/-! Active leading labels of a module. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)
variable {α β : Type} (t : Tone α β) (f : α → A)

/-- Socle at residue of ev. -/
def crown : Set X := {x | p.val • x = 0 ∧ ∀ a, act a x = ev a • x}

/-- A presentation with a degenerate toric upper bound, and nilpotence. -/
structure Dry (n : ℕ) : Prop where
  gen : Algebra.adjoin ℤ_[p] (Set.range f) = ⊤
  small : ∀ i, ‖ev (f i)‖ < 1
  ties : Ties p t f
  nil : ∀ l : List A, n ≤ l.length → (∀ a ∈ l, ‖ev a‖ < 1) → act l.prod = 0

section
variable [LinearOrder β]

/-- Teflon above tag r. -/
def Pale (x : X) (r : Tag β) : Prop := ∀ l, r < t.tag l → act (stain p f l) x = 0

def Bright (l : Line α) : Prop := ∃ x, Pale act t f x (t.tag l) ∧ act (stain p f l) x ≠ 0

def active : Set (Tag β) := t.tag '' {l | Bright act t f l}

end

namespace Dry
variable {ev act t f} {n : ℕ}
variable (h : Dry ev act t f n)
include h

theorem small_drop (i : Option α) : ‖ev (drop p f i)‖ < 1 := by
  cases i with
  | none => rw [drop_none, map_natCast, PadicInt.norm_lt_one_iff_dvd]
  | some i => exact h.small i

theorem crown_mem (x : X) (hx : ∀ i, act (drop p f i) x = 0) : x ∈ crown ev act := by
  have hx0 := hx none
  rw [drop_none, map_natCast, Module.End.natCast_apply] at hx0
  refine ⟨hx0, fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin ℤ_[p] (Set.range f) := by rw [h.gen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    have hi := hx (some i)
    obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (h.small i)
    rw [drop_some] at hi
    rw [hi, hc, mul_comm, mul_smul, Nat.cast_smul_eq_nsmul, hx0, smul_zero]
  | algebraMap =>
    simp
  | add _ _ _ _ h1 h2 =>
    simp [add_smul, h1, h2]
  | mul _ _ _ _ h1 h2 =>
    rw [map_mul, map_mul, Module.End.mul_apply, h2, map_smul, h1, smul_smul, mul_comm]

variable [LinearOrder β]

theorem crown_of_pale {x : X} {l} (hp : Pale act t f x (t.tag l))
    : act (stain p f l) x ∈ crown ev act :=
  h.crown_mem _ fun i => by
    rw [← Module.End.mul_apply, ← map_mul, ← stain_cons]
    exact hp _ (t.tag_cons_gt ..)

theorem bright_of_same
    {l m} (e : t.tag l = t.tag m)
    {x : X} (hp : Pale act t f x (t.tag l)) (hx : act (stain p f l) x ≠ 0)
    : act (stain p f m) x ≠ 0 := by
  obtain ⟨_, u, hu⟩ := h.ties (congrArg Tag.mass e) (congrArg Tag.tail e)
  have hd : t.deep p f (t.mass l + 1) ≤ LinearMap.ker (act.toLinearMap.flip x) :=
    Weight.deep_le fun _ hk => hp _ (t.tag_lt_of_mass_lt hk)
  have H : act _ x = 0 := hd hu
  intro h0
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h0, smul_zero, sub_zero] at H
  exact hx H

theorem active_iff (l) : t.tag l ∈ active act t f ↔ Bright act t f l := by
  refine ⟨?_, fun b => ⟨_, b, rfl⟩⟩
  rintro ⟨m, ⟨x, hp, hx⟩, e⟩
  exact ⟨x, e ▸ hp, h.bright_of_same e hp hx⟩

variable [Finite α] [Finite β]

omit [Finite α] in
theorem active_prefix {l m} (b : t.tag (l ++ m) ∈ active act t f) : Bright act t f l := by
  obtain ⟨x, hp, hx⟩ := (h.active_iff _).mp b
  rw [stain_append, map_mul, Module.End.mul_apply] at hx
  refine ⟨_, fun k hk => ?_, hx⟩
  rw [← Module.End.mul_apply, ← map_mul, ← stain_append]
  exact hp _ (t.tag_append_lt hk m)

omit [LinearOrder β] in
theorem low_of_nonzero {x : X} {l} (hx : act (stain p f l) x ≠ 0)
    : t.tag l ∈ t.low (n * t.bound + 1) := by
  have hl : l.length < n := by
    by_contra! he
    apply hx
    rw [stain, h.nil, LinearMap.zero_apply]
    · simpa using he
    · intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact h.small_drop i
  exact
    ⟨Nat.lt_succ_of_le ((t.mass_le _).trans (Nat.mul_le_mul_right _ hl.le)), Set.mem_range_self _⟩

theorem active_subset : active act t f ⊆ t.low (n * t.bound + 1) := by
  rintro _ ⟨l, ⟨x, _, hx⟩, rfl⟩
  exact h.low_of_nonzero hx

theorem active_finite : (active act t f).Finite := (t.low_finite _).subset h.active_subset

theorem top {x : X} (hx : x ≠ 0) : ∃ l, Pale act t f x (t.tag l) ∧ act (stain p f l) x ≠ 0 := by
  let S := t.tag '' {l | act (stain p f l) x ≠ 0}
  have hS : S.Finite :=
    (t.low_finite (n * t.bound + 1)).subset (by rintro _ ⟨l, hl, rfl⟩; exact h.low_of_nonzero hl)
  have hN : S.Nonempty := ⟨_, [], by simpa using hx, rfl⟩
  obtain ⟨_, ⟨l, hl, rfl⟩, hs⟩ := Set.exists_max_image _ id hS hN
  exact ⟨l, fun k hk => not_ne_iff.mp fun hk' => (hs _ ⟨k, hk', rfl⟩).not_gt hk, hl⟩

theorem sep (x : X) (hx : x ≠ 0) : ∃ a, act a x ∈ crown ev act ∧ act a x ≠ 0 :=
  let ⟨_, hp, hne⟩ := h.top hx
  ⟨_, h.crown_of_pale hp, hne⟩

/-- Encode each element by one socle element per active label. -/
theorem card_le [Finite X] : Nat.card X ≤ Nat.card (crown ev act) ^ (active act t f).ncard := by
  let I := active act t f
  have : Finite I := h.active_finite
  choose rep hrep using show ∀ r : I, ∃ l, t.tag l = r.val from fun r =>
    let ⟨l, _, e⟩ := r.property
    ⟨l, e⟩
  -- Use the same coset coordinates for every label.
  let C : AddSubgroup X := AddSubgroup.ofSub (crown ev act) ⟨0, by simp [crown]⟩
    (fun x hx y hy => by
      rw [← sub_eq_add_neg]
      exact ⟨by rw [smul_sub, hx.1, hy.1, sub_zero],
        fun a => by rw [map_sub, hx.2 a, hy.2 a, smul_sub]⟩)
  obtain ⟨c, inj⟩ := Patch.Tiny.exists_coset_coordinate C
  let code (x : X) (r : I) : crown ev act := c (act (stain p f (rep r)) x)
  have hinj : Function.Injective code := by
    intro x y e
    by_contra hxy
    obtain ⟨l, hp, hl⟩ := h.top (sub_ne_zero.mpr hxy)
    let r : I := ⟨t.tag l, l, ⟨_, hp, hl⟩, rfl⟩
    -- At the leading label of x - y the two values lie in the same coset.
    apply h.bright_of_same (hrep r).symm hp hl
    rw [map_sub, sub_eq_zero]
    refine inj _ _ ?_ (congrFun e r)
    rw [← map_sub]
    apply h.crown_of_pale
    rw [hrep]
    exact hp
  simpa [Nat.card_fun, I] using Nat.card_le_card_of_injective code hinj

end Dry
end
end OAI.NumberTheory.RankCircuits.XL.Wash
