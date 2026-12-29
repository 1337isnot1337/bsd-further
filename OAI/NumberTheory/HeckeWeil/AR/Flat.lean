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

/-- Combination set intended to give the positive hull in case of linear extension. -/
def coneJoin {X : Type*} [Cone X] (S : Set X) (z : X) : Set X :=
  {p | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ p = cadd x (dil t z)}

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

lemma add_shear (h : Rotates x y z) (t : ℝ) : Rotates (cadd x (dil t z)) y z := by
  have r (w : X) : Rotates w (dil t z) z :=
    (((rotates_self z w).cycle.dil t).cycle)
  rw [Rotates, move_cadd (h.dil t), r, r, h]; ring

lemma pair_shear (h : Rotates x y z) (s t : ℝ) :
    pair (cadd x (dil s z)) (cadd y (dil t z)) =
    pair x y + pair (dil s z) y + pair x (dil t z) + pair (dil s z) (dil t z) := by
  rw [pair_comm, ((add_shear h s).dil t).cycle, pair_comm y,
    pair_comm (dil t z), (h.dil s).swap.cycle,
    (rotates_dil z x s t).cycle.cycle]
  ring

lemma sum_shear (h : Rotates x y z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cadd (cadd x (dil s z)) (cadd y (dil t z)) = cadd (cadd x y) (dil (s + t) z) := by
  rw [← ((add_shear h s).dil t).assoc, move_cadd (h.dil s), dil_add hs ht,
    (rotates_dil z (cadd x y) s t).cycle.cycle.assoc]

lemma subset_coneJoin (S : Set X) (z : X) : S ⊆ coneJoin S z :=
  fun x hx => ⟨x, hx, 0, le_rfl, by simp⟩

lemma mem_coneJoin (h : (0 : X) ∈ S) (z : X) : z ∈ coneJoin S z :=
  ⟨0, h, 1, zero_le_one, by simp⟩

/-- Can enlarge a flat by any point whose pairing is linear on the flat. -/
lemma ConeFlat.extend (h : ConeFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    ConeFlat (coneJoin S z) where
  zero_mem := subset_coneJoin _ _ h.zero_mem
  dil_mem := by
    rintro _ ⟨x, hx, s, hs, rfl⟩ t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]
      exact subset_coneJoin _ _ h.zero_mem
    exact ⟨_, h.dil_mem hx t, t * s, mul_nonneg ht hs, by rw [dil_cadd, dil_dil ht hs]⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, s + t, add_nonneg hs ht, sum_shear (hz x hx y hy) hs ht⟩
  linear := by
    rintro _ _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩ ⟨w, hw, u, hu, rfl⟩
    rw [sum_shear (hz x hx y hy) hs ht,
      pair_shear (hz _ (h.cadd_mem hx hy) w hw),
      pair_shear (hz _ hx w hw), pair_shear (hz _ hy w hw),
      h.linear hx hy hw, (hz x hx y hy).dil u]
    simp only [pair_dil_left (add_nonneg hs ht), pair_dil_left hs, pair_dil_left ht]
    ring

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

lemma MaxFlat.flat (h : MaxFlat S) : ConeFlat S := h.1

/-- Membership in a maximal flat by testing linearity. -/
lemma MaxFlat.mem (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : z ∈ S :=
  h.2 (h.flat.extend hz) (subset_coneJoin ..) (mem_coneJoin h.flat.zero_mem z)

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

lemma coneFlat_ray (x : X) : ConeFlat (coneJoin {0} x) :=
  coneFlat_zero.extend (by rintro _ rfl _ rfl; exact rotates_self ..)

lemma coneFlat_pair (x y : X) : ConeFlat (coneJoin (coneJoin {0} x) y) := by
  apply (coneFlat_ray x).extend
  rintro _ ⟨_, rfl, s, _, rfl⟩ _ ⟨_, rfl, t, _, rfl⟩
  rw [zero_cadd, zero_cadd]
  exact rotates_dil ..

lemma exists_maxFlat_pair (x y : X) : ∃ S, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨S, h, hS⟩ := (coneFlat_pair x y).exists_max
  exact ⟨S, hS, h (subset_coneJoin _ _ (mem_coneJoin (S := {0}) rfl x)),
    h (mem_coneJoin (coneFlat_ray x).zero_mem y)⟩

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

/-- On a flat, test the distributivity gap against its own pairing.
The resulting monotone valuation cannot see the part of either joinand above `x`. -/
lemma MaxFlat.distrib (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    x ⊓ (y ⊔ z) = x ⊓ y ⊔ x ⊓ z := by
  let a := x ⊓ (y ⊔ z)
  let b := x ⊓ y ⊔ x ⊓ z
  have ba : b ≤ a := sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
  have ha : a ∈ S := h.inf_mem hx (h.sup_mem hy hz)
  have hb : b ∈ S := h.sup_mem (h.inf_mem hx hy) (h.inf_mem hx hz)
  let F (w : X) := pair w a - pair w b
  have mono : Monotone F := by
    intro u v huv
    unfold F
    linarith only [pair_mono_diff huv ba]
  have add {u v} (hu : u ∈ S) (hv : v ∈ S) : F (u ⊓ v) + F (u ⊔ v) = F u + F v := by
    unfold F
    rw [sub_add_sub_comm, h.flat.pair_sort hu hv ha, h.flat.pair_sort hu hv hb, sub_add_sub_comm]
  -- The increments from x ⊓ w to x and to w are orthogonal.
  have cut (w : X) (hw : x ⊓ w ≤ b) : F w ≤ F (x ⊓ w) := by
    have r := dist_sq_rectangle x w
    rw [← dist_inf_eq_sup', dist_sq_eq, dist_sq_eq, dist_sq_eq, pair_comm x w,
      pair_comm (x ⊓ w) w] at r
    have lo := pair_mono_diff (inf_le_right : x ⊓ w ≤ w) hw
    rw [pair_self] at lo
    unfold F
    linarith only [r, lo, pair_mono_diff (inf_le_right : x ⊓ w ≤ w) (inf_le_left : a ≤ x)]
  have e : F a ≤ F b := by
    refine (mono (inf_le_right : a ≤ y ⊔ z)).trans ?_
    have m := mono (inf_le_inf (inf_le_right : x ⊓ y ≤ y) (inf_le_right : x ⊓ z ≤ z))
    linarith only [m, cut y le_sup_left, cut z le_sup_right, add hy hz,
      add (h.inf_mem hx hy) (h.inf_mem hx hz)]
  unfold F at e
  rw [pair_self, pair_self, pair_comm b] at e
  exact dist_le_zero.mp (by nlinarith only [dist_sq_eq a b, e])

end OAI.NumberTheory.HeckeWeil.AR
