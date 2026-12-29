/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.WBT

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set

/-- Equality in the basic concavity estimate. -/
def Rotates {X : Type*} [Cone X] (x y z : X) : Prop := pair (cadd x y) z = pair x z + pair y z

/-- Cone-flat, not necessarily closed. -/
structure ConeFlat {X : Type*} [Cone X] (S : Set X) : Prop where
  zero_mem : 0 ∈ S
  dil_mem {x} : x ∈ S → ∀ t, dil t x ∈ S
  cadd_mem {x y} : x ∈ S → y ∈ S → cadd x y ∈ S
  linear {x y z} : x ∈ S → y ∈ S → z ∈ S → pair (cadd x y) z = pair x z + pair y z

def MaxFlat {X : Type*} [Cone X] (S : Set X) : Prop := Maximal ConeFlat S

section
variable {X : Type*} [Cone X] {S : Set X} {x y z : X}

lemma Rotates.swap (h : Rotates x y z) : Rotates y x z := by
  rw [Rotates, cadd_comm, h, add_comm]

/-- Associativity: expand to bound squared distance. Key: when pairing
`(x+y)+z` with `x+(y+z)`, expand the first sum into three terms and then
retain `pair x (y+z)` when expanding the second. -/
lemma Rotates.assoc (h : Rotates x y z) :
    cadd (cadd x y) z = cadd x (cadd y z) := by
  symm
  apply eq_cadd
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, h]
  have p := pair_cadd x (cadd y z) y
  have q := pair_cadd x (cadd y z) z
  rw [pair_cadd_left, pair_comm (cadd x _) y] at p
  rw [pair_cadd_right, pair_comm (cadd x _) z] at q
  have e := pair_cadd x y (cadd x (cadd y z))
  rw [pair_comm x, pair_cadd_left] at e
  linarith

/-- Rotation: compare squared norms after reassociating. -/
lemma Rotates.cycle (h : Rotates x y z) : Rotates y z x := by
  have e := congrArg (fun p => size p ^ 2) h.assoc
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, size_sq_cadd, h] at e
  rw [Rotates, pair_comm _ x, pair_comm y x, pair_comm z x]
  linarith

lemma Rotates.dil (h : Rotates x y z) (t : ℝ) : Rotates x y (dil t z) := by
  rcases le_total t 0 with ht | ht
  · simp [Rotates, dil_nonpos ht]
  rw [Rotates, pair_dil_right ht, pair_dil_right ht, pair_dil_right ht, h, mul_add]

lemma rotates_self (x z : X) : Rotates x x z := by
  rw [Rotates, cadd_self, pair_dil_left (by norm_num)]
  ring

lemma rotates_dil (x z : X) (s t : ℝ) : Rotates (dil s x) (dil t x) z :=
  (((rotates_self x z).cycle.dil s).cycle.dil t).cycle

lemma move_cadd (h : Rotates x y z) : cadd (cadd x z) y = cadd (cadd x y) z := by
  rw [h.assoc, h.swap.cycle.assoc, cadd_comm z y]

section RotatesPair
variable {x' y' : X}
  (hl : Rotates x x' y) (hl' : Rotates x x' y')
  (hr : Rotates y y' x) (hr' : Rotates y y' (cadd x x'))
include hl hl' hr hr'

lemma Rotates.cadd_left : Rotates (cadd x y) x' y' := by
  rw [Rotates, move_cadd hl, hr'.cycle.cycle, hl', hr.cycle.cycle]
  ring

lemma Rotates.interchange : cadd (cadd x y) (cadd x' y') = cadd (cadd x x') (cadd y y') := by
  rw [← (Rotates.cadd_left hl hl' hr hr').assoc, move_cadd hl, hr'.cycle.cycle.assoc]

lemma Rotates.pair_cadd_cadd :
    pair (cadd x y) (cadd x' y') = pair x x' + pair y y' + pair x y' + pair y x' := by
  rw [pair_comm, (Rotates.cadd_left hl hl' hr hr').cycle,
    pair_comm x', pair_comm y', hl.swap.cycle, hr.cycle.cycle, pair_comm y x']
  ring

end RotatesPair

lemma ConeFlat.geoconvex (h : ConeFlat S) : Geoconvex S := by
  intro x hx y hy t
  rw [chord_eq_cadd]
  exact h.cadd_mem (h.dil_mem hx _) (h.dil_mem hy _)

lemma ConeFlat.exists_max (h : ConeFlat S) : ∃ T, S ⊆ T ∧ MaxFlat T := by
  refine zorn_subset_nonempty {S : Set X | ConeFlat S} ?_ S h
  intro c hc hdir hne
  change ∀ ⦃S⦄, S ∈ c → ConeFlat S at hc
  refine ⟨⋃₀ c, ?_, fun S hS => subset_sUnion_of_mem hS⟩
  constructor
  · obtain ⟨T, hT⟩ := hne
    exact ⟨T, hT, (hc hT).zero_mem⟩
  · rintro x ⟨T, hT, hx⟩ t
    exact ⟨T, hT, (hc hT).dil_mem hx t⟩
  · rintro x y ⟨T, hT, hx⟩ ⟨U, hU, hy⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    exact ⟨V, hV, (hc hV).cadd_mem (i hx) (j hy)⟩
  · rintro x y z ⟨T, hT, hx⟩ ⟨U, hU, hy⟩ ⟨W, hW, hz⟩
    obtain ⟨V, hV, i, j⟩ := hdir.directedOn T hT U hU
    obtain ⟨_, h', k, l⟩ := hdir.directedOn V hV W hW
    exact (hc h').linear (k (i hx)) (k (j hy)) (l hz)

/-- Combine two cone-flat families whose cross pairings are linear. -/
lemma ConeFlat.exists_max_sum {T : Set X}
    (hS : ConeFlat S) (hT : ConeFlat T)
    (hrot : ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T, Rotates x x' y)
    (hrot' : ∀ y ∈ T, ∀ y' ∈ T, ∀ x ∈ S, Rotates y y' x) :
    ∃ Z : Set X, MaxFlat Z ∧ S ⊆ Z ∧ T ⊆ Z := by
  let W := {z | ∃ x ∈ S, ∃ y ∈ T, cadd x y = z}
  suffices hw : ConeFlat W by
    obtain ⟨Z, hsub, hZ⟩ := hw.exists_max
    exact ⟨Z, hZ, fun x hx => hsub ⟨x, hx, 0, hT.zero_mem, cadd_zero _⟩,
      fun y hy => hsub ⟨0, hS.zero_mem, y, hy, zero_cadd _⟩⟩
  have hi {x x' y y'} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) (hy' : y' ∈ T) :=
    Rotates.interchange (hrot _ hx _ hx' _ hy) (hrot _ hx _ hx' _ hy')
      (hrot' _ hy _ hy' _ hx) (hrot' _ hy _ hy' _ (hS.cadd_mem hx hx'))
  have hp {x x' y y'} (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) (hy' : y' ∈ T) :=
    Rotates.pair_cadd_cadd (hrot _ hx _ hx' _ hy) (hrot _ hx _ hx' _ hy')
      (hrot' _ hy _ hy' _ hx) (hrot' _ hy _ hy' _ (hS.cadd_mem hx hx'))
  constructor
  · exact ⟨0, hS.zero_mem, 0, hT.zero_mem, cadd_zero _⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩ t
    exact ⟨_, hS.dil_mem hx t, _, hT.dil_mem hy t, (dil_cadd ..).symm⟩
  · rintro _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩
    exact ⟨_, hS.cadd_mem hx hx', _, hT.cadd_mem hy hy', (hi hx hx' hy hy').symm⟩
  · rintro _ _ _ ⟨x, hx, y, hy, rfl⟩ ⟨x', hx', y', hy', rfl⟩ ⟨u, hu, v, hv, rfl⟩
    rw [hi hx hx' hy hy', hp (hS.cadd_mem hx hx') hu (hT.cadd_mem hy hy') hv,
      hp hx hu hy hv, hp hx' hu hy' hv, hS.linear hx hx' hu, hT.linear hy hy' hv,
      hrot _ hx _ hx' _ hv, hrot' _ hy _ hy' _ hu]
    ring

lemma coneFlat_dil (z : X) : ConeFlat {w | ∃ t : ℝ, 0 ≤ t ∧ w = dil t z} := by
  refine ⟨⟨0, le_rfl, by simp⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ t
    exact ⟨_, mul_nonneg (le_max_right t 0) hs,
      by rw [← dil_dil (le_max_right t 0) hs, dil_max_zero]⟩
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨_, add_nonneg hs ht, (dil_add hs ht z).symm⟩
  · rintro _ _ w ⟨s, _, rfl⟩ ⟨t, _, rfl⟩ _
    exact rotates_dil ..

/-- A flat extends along the ray of any point whose pairing is linear on it. -/
lemma ConeFlat.exists_max_with (h : ConeFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    ∃ T, MaxFlat T ∧ S ⊆ T ∧ z ∈ T := by
  obtain ⟨T, hT, hS, hZ⟩ := h.exists_max_sum (coneFlat_dil z)
    (by rintro x hx y hy _ ⟨t, _, rfl⟩; exact (hz x hx y hy).dil t)
    (by rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩ _ _; exact rotates_dil ..)
  exact ⟨T, hT, hS, hZ ⟨1, zero_le_one, by simp⟩⟩

lemma MaxFlat.flat (h : MaxFlat S) : ConeFlat S := h.1

/-- Membership in a maximal flat by testing linearity. -/
lemma MaxFlat.mem (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : z ∈ S := by
  obtain ⟨T, hT, hS, hZ⟩ := h.flat.exists_max_with hz
  exact h.2 hT.flat hS hZ

lemma MaxFlat.closed (h : MaxFlat S) : IsClosed S := by
  apply isClosed_of_closure_subset
  intro z hz
  refine h.mem fun x hx y hy => ?_
  exact isClosed_eq (continuous_const.pair continuous_id)
    ((continuous_const.pair continuous_id).add (continuous_const.pair continuous_id))
    |>.closure_subset_iff.mpr (fun z' hz' => h.flat.linear hx hy hz') hz

lemma coneFlat_zero : ConeFlat ({0} : Set X) where
  zero_mem := rfl
  dil_mem := by rintro _ rfl; simp
  cadd_mem := by rintro _ _ rfl rfl; simp
  linear := by rintro _ _ _ rfl rfl rfl; simp

lemma exists_maxFlat_pair (x y : X) : ∃ S, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨S, hS, hx, hy⟩ := (coneFlat_dil x).exists_max_with (z := y) (by
    rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩
    exact rotates_dil ..)
  exact ⟨S, hS, hx ⟨1, zero_le_one, by simp⟩, hy⟩

section
variable
  {Y : Type*} [Cone Y]
  {f : X → Y} {c : ℝ} (hz : f 0 = 0) (hd : ∀ x y, dist (f x) (f y) = c * dist x y)

include hz hd

lemma ConeFlat.image (h : ConeFlat S) : ConeFlat (f '' S) where
  zero_mem := ⟨0, h.zero_mem, hz⟩
  dil_mem := by
    rintro _ ⟨x, hx, rfl⟩ t
    exact ⟨_, h.dil_mem hx t, similarity_dil hz hd x t⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, similarity_cadd hz hd x y⟩
  linear := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz', rfl⟩
    rw [← similarity_cadd hz hd, similarity_pair hz hd, similarity_pair hz hd,
      similarity_pair hz hd, h.linear hx hy hz', mul_add]

end

section
variable {B : Type*} [AxialCone B] {T : Set B}

lemma MaxFlat.anchor_mem (h : MaxFlat T) (t : ℝ) : anchor t ∈ T := by
  refine h.mem fun _ _ _ _ => ?_
  simp [Rotates, mul_add]

lemma MaxFlat.shift_mem (h : MaxFlat T) {w} (hw : w ∈ T) (t : ℝ) : shift w t ∈ T := by
  rw [← cadd_anchor]
  exact h.flat.cadd_mem hw (h.anchor_mem t)

end

end

/-! ## The lattice structure -/

variable {X : Type*} [WBTCone X] {S : Set X} {x y z : X}

lemma ConeFlat.pair_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  refine le_antisymm ?_ (pair_supermod ..)
  rw [← h.linear hx hy hz, ← cadd_sort]
  exact pair_cadd ..

/-- By `pair_sort`, pairings with `x ⊓ y` and `x ⊔ y` on the flat have sum
linear on the flat. Thus each of them is already linear (by superadditivity). -/
lemma ConeFlat.roll_sort (h : ConeFlat S) (hx : x ∈ S) (hy : y ∈ S)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : Rotates a b (x ⊓ y) ∧ Rotates a b (x ⊔ y) := by
  have e {w} (hw : w ∈ S) :
      pair w (x ⊓ y) + pair w (x ⊔ y) = pair w x + pair w y := by
    rw [pair_comm w, pair_comm w, pair_comm w x, pair_comm w y]
    exact h.pair_sort hx hy hw
  have k := e (h.cadd_mem ha hb)
  rw [h.linear ha hb hx, h.linear ha hb hy] at k
  unfold Rotates
  constructor <;> linarith [e ha, e hb, pair_cadd a b (x ⊓ y), pair_cadd a b (x ⊔ y)]

lemma MaxFlat.inf_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).1

lemma MaxFlat.sup_mem (h : MaxFlat S) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  h.mem fun _ ha _ hb => (h.flat.roll_sort hx hy ha hb).2

lemma ConeFlat.cancel (h : ConeFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hi : x ⊓ z = y ⊓ z) (hs : x ⊔ z = y ⊔ z) : x = y := by
  have e {w} (hw : w ∈ S) : pair x w = pair y w := by
    apply add_right_cancel (b := pair z w)
    rw [← h.pair_sort hx hz hw, hi, hs, h.pair_sort hy hz hw]
  apply eq_of_pair
  · rw [pair_comm, ← e hx, pair_self]
  · rw [e hy, pair_self]

/-- Distributivity criterion, proved directly on a sublattice. -/
lemma distLaw_of_cancel {L : Type*} [Lattice L] [IsModularLattice L] (T : Set L)
    (hi : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊓ b ∈ T)
    (hs : ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ⊔ b ∈ T)
    (hc : ∀ ⦃a b c⦄, a ∈ T → b ∈ T → c ∈ T → a ⊓ c = b ⊓ c → a ⊔ c = b ⊔ c → a = b)
    {a b c} (ha : a ∈ T) (hb : b ∈ T) (hz : c ∈ T) :
    a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  let u := a ⊓ (b ⊔ c)
  let m := b ⊓ c ⊔ u
  let v := u ⊓ c ⊔ b ⊓ (c ⊔ u)
  have hu : u ∈ T := hi ha (hs hb hz)
  have e : m = v := by
    apply hc (hs (hi hb hz) hu) (hs (hi hu hz) (hi hb (hs hz hu))) hz
    · rw [sup_inf_assoc_of_le _ inf_le_right,
        sup_inf_assoc_of_le _ (show u ⊓ c ≤ c from inf_le_right),
        inf_assoc b (c ⊔ u), inf_eq_right.mpr (show c ≤ c ⊔ u from le_sup_left), sup_comm]
    · have hbcu : c ⊔ u ≤ c ⊔ b := sup_le le_sup_left
        (by rw [sup_comm c b]; exact inf_le_right)
      rw [sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show b ⊓ c ≤ c from inf_le_right),
        sup_comm _ c, ← sup_assoc, sup_eq_left.mpr (show u ⊓ c ≤ c from inf_le_right),
        ← sup_inf_assoc_of_le _ (show c ≤ c ⊔ u from le_sup_left), inf_eq_right.mpr hbcu]
  refine le_antisymm ?_ (sup_le (inf_le_inf le_rfl le_sup_left)
    (inf_le_inf le_rfl le_sup_right))
  calc
    u ≤ (a ⊓ c ⊔ b) ⊓ a := by
      refine le_inf ((show u ≤ m from le_sup_right).trans ?_) inf_le_left
      rw [e]
      exact sup_le_sup (inf_le_inf inf_le_left le_rfl) inf_le_left
    _ = _ := by rw [sup_inf_assoc_of_le _ inf_le_left, inf_comm b, sup_comm]

lemma MaxFlat.distrib (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z :=
  distLaw_of_cancel S (fun _ _ => h.inf_mem) (fun _ _ => h.sup_mem)
    (fun _ _ _ => h.flat.cancel) hx hy hz

end OAI.NumberTheory.HeckeWeil.AR
