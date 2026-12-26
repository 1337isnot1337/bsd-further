/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Pair
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Split

/-!
# Stability under packet partitions

The stable cuts form a sublattice; any packet distributes with stable cuts.
Passing to either subinterval (below or above a stable cut) induces a fan,
by intersecting/projecting packets. This preserves packet meets, not a
generic property of projecting in a modular lattice. Complementary pairs
in the induced fan are exactly the induced pairs; stable cuts are the same
as before, restricted to that interval.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable
  {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y z u v : L} {Λ Λ' Λ'' ι κ : Type*} {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}
  {s t : Finset Λ} {d e : Λ → ℝ} {C : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L}

namespace IsFan
variable (h : IsFan lo hi a P)
include h

theorem stable_lo : FanStable lo hi a P lo :=
  ⟨left_mem_Icc.mpr h.le, fun hp => (h.compl hp).splits_lo⟩

theorem stable_hi : FanStable lo hi a P hi :=
  ⟨right_mem_Icc.mpr h.le, fun hp => (h.compl hp).splits_hi⟩

end IsFan

namespace FanStable

theorem comp (h : FanStable lo hi a P u) (f : Λ' → Λ) (hf : Function.Injective f)
    : FanStable lo hi a (P ∘ f) u :=
  ⟨h.mem, fun hp => h.splits (hp.of_comp hf)⟩

theorem sup (h : FanStable lo hi a P u) (k : FanStable lo hi a P v) : FanStable lo hi a P (u ⊔ v) :=
  ⟨⟨h.mem.1.trans le_sup_left, sup_le h.mem.2 k.mem.2⟩, fun hp => (h.splits hp).join (k.splits hp)⟩

theorem fjoin
    {S : Finset ι} {f : ι → L} (h : FanStable lo hi a P u) (k : ∀ i ∈ S, FanStable lo hi a P (f i))
    : FanStable lo hi a P (fjoin u S f) :=
  fjoin_mem (fun _ _ => sup) h k

variable [IsModularLattice L]

theorem inf (h : FanStable lo hi a P u) (k : FanStable lo hi a P v) : FanStable lo hi a P (u ⊓ v) :=
  ⟨⟨le_inf h.mem.1 k.mem.1, inf_le_left.trans h.mem.2⟩, fun hp => (h.splits hp).meet (k.splits hp)⟩

theorem fmeet
    {S : Finset ι} {f : ι → L} (h : FanStable lo hi a P u) (k : ∀ i ∈ S, FanStable lo hi a P (f i))
    : FanStable lo hi a P (fmeet u S f) :=
  fmeet_mem (fun _ _ => inf) h k

end FanStable

namespace IsFan
section Distrib

variable
  [IsModularLattice L] [Nontrivial Λ]
  (h : IsFan lo hi a P) (hu : FanStable lo hi a P u) (hv : FanStable lo hi a P v) (i : Λ) (b : ℝ)
include h hu hv

theorem sup_inf : (u ⊔ v) ⊓ P i b = u ⊓ P i b ⊔ v ⊓ P i b := by
  obtain ⟨_, hp⟩ := h.exists_pair i b
  exact (hu.splits hp).sup_inf (hv.splits hp)

theorem inf_sup : (u ⊓ v) ⊔ P i b = (u ⊔ P i b) ⊓ (v ⊔ P i b) := by
  obtain ⟨_, hp⟩ := h.exists_pair i b
  exact (hu.splits hp).inf_sup (hv.splits hp)

theorem inf_sup_left : u ⊓ (v ⊔ P i b) = u ⊓ v ⊔ u ⊓ P i b := by
  obtain ⟨_, hp⟩ := h.exists_pair i b
  exact (hu.splits hp).inf_sup_left (hv.splits hp)

theorem sup_inf_left : u ⊔ v ⊓ P i b = (u ⊔ v) ⊓ (u ⊔ P i b) := by
  obtain ⟨_, hp⟩ := h.exists_pair i b
  exact (hu.splits hp).sup_inf_left (hv.splits hp)

end Distrib
end IsFan

-- A useful general lemma for transferring FanPair along operations on
-- cuts, given exactness on short packet meets.
variable {hi' : M} {P' : Λ → ℝ → M}

theorem fanPair_map_iff
    (f : L → M)
    (hm : ∀ (s : Finset Λ) d,
      (∀ i ∈ s, 0 ≤ d i) → s.sum d ≤ a → packetMeet hi' P' s d = f (packetMeet hi P s d))
    {x y : M}
    : FanPair hi' a P' x y ↔ ∃ z w, FanPair hi a P z w ∧ x = f z ∧ y = f w := by
  -- Both sides of a partition are short. Use the same witnesses in either direction.
  have images {s t : Finset Λ} {d e : Λ → ℝ}
      (hd : ∀ i ∈ s, 0 ≤ d i) (he : ∀ i ∈ t, 0 ≤ e i) (htot : s.sum d + t.sum e = a) :
      packetMeet hi' P' s d = f (packetMeet hi P s d) ∧
      packetMeet hi' P' t e = f (packetMeet hi P t e) :=
    ⟨hm s d hd (htot ▸ le_add_of_nonneg_right (Finset.sum_nonneg he)),
      hm t e he (htot ▸ le_add_of_nonneg_left (Finset.sum_nonneg hd))⟩
  constructor
  · rintro ⟨s, t, d, e, hdj, hd, he, htot, rfl, rfl⟩
    exact ⟨_, _, .mk hdj hd he htot, images hd he htot⟩
  · rintro ⟨_, _, ⟨s, t, d, e, hdj, hd, he, htot, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨s, t, d, e, hdj, hd, he, htot, images hd he htot⟩

theorem packetMeet_lower (hu : u ≤ hi) (P : Λ → ℝ → L) (s d)
    : packetMeet u (fun g t => u ⊓ P g t) s d = u ⊓ packetMeet hi P s d := by
  have meet (x y : L) : u ⊓ (x ⊓ y) = (u ⊓ x) ⊓ (u ⊓ y) := by
    rw [inf_inf_inf_comm u x u y, inf_idem]
  rw [packetMeet, packetMeet, map_fmeet (u ⊓ ·) meet, inf_eq_left.mpr hu]

theorem fanPair_lower_iff (hu : u ≤ hi)
    : FanPair u a (fun g t => u ⊓ P g t) x y ↔ ∃ z w, FanPair hi a P z w ∧ x = u ⊓ z ∧ y = u ⊓ w :=
  fanPair_map_iff (u ⊓ ·) (fun _ _ _ _ => packetMeet_lower hu P ..)

namespace IsFan

theorem lower (h : IsFan lo hi a P) (hu : FanStable lo hi a P u)
    : IsFan lo u a (fun g t => u ⊓ P g t) where
  le := hu.mem.1
  pos := h.pos
  mem _ _ := ⟨le_inf hu.mem.1 (h.lo_le ..), inf_le_left⟩
  anti g _ _ ht := inf_le_inf le_rfl (h.anti g ht)
  zero g := by rw [h.zero, inf_eq_left.mpr hu.mem.2]
  full g := by rw [h.full, inf_eq_right.mpr hu.mem.1]
  compl hp := by
    obtain ⟨_, _, hp', rfl, rfl⟩ := (fanPair_lower_iff hu.mem.2).mp hp
    exact (h.compl hp').lower (hu.splits hp')

end IsFan

/-- Restricting the interval adds the same bound to membership and to each splitting test.
It suffices to check the bound once, even if there are no packet pairs. -/
private theorem fanStable_restrict_iff {l r : L} {Q : Λ → ℝ → L} {bound : Prop} (f : L → L)
    (pairs : ∀ {x y}, FanPair r a Q x y ↔ ∃ z w, FanPair hi a P z w ∧ x = f z ∧ y = f w)
    (split : ∀ {x y}, FanPair hi a P x y → (SplitsAt (f x) (f y) v ↔ SplitsAt x y v ∧ bound))
    (mem : v ∈ Icc l r ↔ v ∈ Icc lo hi ∧ bound) :
    FanStable l r a Q v ↔ FanStable lo hi a P v ∧ bound := by
  constructor
  · intro hv
    obtain ⟨hm, hb⟩ := mem.mp hv.mem
    refine ⟨⟨hm, fun hp => ?_⟩, hb⟩
    have image := pairs.mpr ⟨_, _, hp, rfl, rfl⟩
    exact ((split hp).mp (hv.splits image)).1
  · rintro ⟨hv, hb⟩
    refine ⟨mem.mpr ⟨hv.mem, hb⟩, fun hp => ?_⟩
    obtain ⟨_, _, p, rfl, rfl⟩ := pairs.mp hp
    exact (split p).mpr ⟨hv.splits p, hb⟩

theorem FanStable.lower_iff (hu : FanStable lo hi a P u)
    : FanStable lo u a (fun g t => u ⊓ P g t) v ↔ FanStable lo hi a P v ∧ v ≤ u := by
  apply fanStable_restrict_iff (u ⊓ ·) (fanPair_lower_iff hu.mem.2)
    (fun hp => (hu.splits hp).meet_iff)
  exact ⟨fun hv => ⟨⟨hv.1, hv.2.trans hu.mem.2⟩, hv.2⟩, fun ⟨hv, hle⟩ => ⟨hv.1, hle⟩⟩

namespace IsFan
variable [IsModularLattice L] (h : IsFan lo hi a P) (hu : FanStable lo hi a P u)
include h hu

theorem packetMeet_upper_short (hd : ∀ i ∈ s, 0 ≤ d i) (htot : s.sum d ≤ a)
    : packetMeet hi (fun g t => u ⊔ P g t) s d = u ⊔ packetMeet hi P s d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (sup_eq_right.mpr hu.mem.2).symm
  | @insert i s hi' ih =>
    rw [Finset.sum_insert hi'] at htot
    have hi := hd i (Finset.mem_insert_self ..)
    have hd' : ∀ j ∈ s, 0 ≤ d j := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    rw [packetMeet_insert, packetMeet_insert, ih hd' ((le_add_of_nonneg_left hi).trans htot)]
    apply SplitsAt.raw_distrib
    have hle := le_sub_iff_add_le.mpr htot
    have hp := h.pair_one hi' (hi.trans hle) hd' (sub_add_cancel ..)
    exact (sup_le inf_le_left inf_le_left).antisymm
      ((hu.splits hp).sup.ge.trans (sup_le_sup (inf_le_inf le_rfl (h.anti i hle)) le_rfl))

theorem fanPair_upper_iff
    : FanPair hi a (fun g t => u ⊔ P g t) x y ↔ ∃ z w, FanPair hi a P z w ∧ x = u ⊔ z ∧ y = u ⊔ w :=
  fanPair_map_iff (u ⊔ ·) (fun _ _ => h.packetMeet_upper_short hu)

theorem upper : IsFan u hi a (fun g t => u ⊔ P g t) where
  le := hu.mem.2
  pos := h.pos
  mem _ _ := ⟨le_sup_left, sup_le hu.mem.2 (h.le_hi ..)⟩
  anti g _ _ ht := sup_le_sup le_rfl (h.anti g ht)
  zero g := by rw [h.zero, sup_eq_right.mpr hu.mem.2]
  full g := by rw [h.full, sup_eq_left.mpr hu.mem.1]
  compl hp := by
    obtain ⟨_, _, hp', rfl, rfl⟩ := (h.fanPair_upper_iff hu).mp hp
    exact (h.compl hp').upper (hu.splits hp')

theorem stable_upper_iff
    : FanStable u hi a (fun g t => u ⊔ P g t) v ↔ FanStable lo hi a P v ∧ u ≤ v := by
  apply fanStable_restrict_iff (u ⊔ ·) (h.fanPair_upper_iff hu)
    (fun hp => (hu.splits hp).join_iff)
  exact ⟨fun hv => ⟨⟨hu.mem.1.trans hv.1, hv.2⟩, hv.1⟩, fun ⟨hv, hle⟩ => ⟨hle, hv.2⟩⟩

end IsFan
end OAI.NumberTheory.BSD.RADCOM
