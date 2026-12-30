/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Deck

/-! Variance score via Walsh expansion. -/

@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Mix

open Walsh

variable {n h k l : ℕ}

variable (m : Mix n h k l)

/-- Packet mass. -/
def mass (f : Lane n l → ℝ) (y : Lane h l) (u : ℕ) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, f (m.get (y, i))

/-- Sum squared packet mass over all levels. -/
def dispersion (f : Lane n l → ℝ) : ℝ :=
  ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, m.mass f y u r ^ 2

/-- Center by lane average. -/
def center (f : Lane n l → ℝ) : Lane n l → ℝ := fun x => f x - (∑ z, f z) / Fintype.card (Lane n l)

/-- Thus, on centered function: squared errors forecasting from mean. -/
def variance (f : Lane n l → ℝ) : ℝ := m.dispersion (center f)

variable (f : Lane n l → ℝ)

lemma mass_corr (y : Lane h l) (u : ℕ) :
    ∑ r ∈ heads k u, m.mass f y u r ^ 2 =
      ∑ i, ∑ j ∈ packet u 0,
        f (m.get (y, i)) * f (m.get (0, j) + m.get (y, i)) := by
  rw [← sum_packets u]
  refine sum_congr rfl fun r _ => ?_
  rw [mass, sq, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mem_packet.mp hi, sum_packet_translate i, mul_sum]
  simp [← map_add]

/-- Dispersion is energy weighted by total penalty. Each level via correlation at the shifts
comprising the packet subspace. -/
lemma dispersion_eq :
    (Fintype.card (Lane n l) : ℝ) * m.dispersion f = ∑ w, m.total w * cf f w ^ 2 := by
  simp only [total, sum_mul, dispersion]
  rw [sum_comm (f := fun w u => m.loss u w * cf f w ^ 2), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have reindex :=
    Equiv.sum_comp m.get.toEquiv (fun z => ∑ j ∈ packet u 0, f z * f (m.get (0, j) + z))
  rw [Fintype.sum_prod_type] at reindex
  simp_rw [mass_corr]
  refine (congrArg (_ * ·) reindex).trans ?_
  rw [sum_comm, mul_sum]
  simp_rw [corr]
  rw [sum_comm]; simp [loss, sum_mul]

lemma center_zero : cf (center f) 0 = 0 := by
  rw [cf_zero]
  simp [center, sum_sub_distrib]
  field_simp; simp

/-- Centering removes exactly the zero frequency from the dispersion formula. -/
lemma variance_eq :
    (Fintype.card (Lane n l) : ℝ) * m.variance f =
      ∑ w ∈ univ.erase 0, m.total w * cf f w ^ 2 := by
  rw [variance, dispersion_eq]
  refine (sum_erase univ (a := 0) ?_).symm.trans ?_
  · simp [center_zero]
  refine sum_congr rfl fun w hw => ?_
  have h := ch_vanish (mem_erase.mp hw).1
  simp only [cf, center, mul_sub, sum_sub_distrib, ← sum_mul, h, zero_mul, sub_zero]

/-- Short deck of mixers with low average total penalty on each nontrivial character. -/
def deck (he : n = h + k) (l : ℕ) : Fin (rounds n k l) → Mix n h k l := (short_deck he).choose

/-- Apply the deck bound at each nonzero frequency, then use Walsh energy. -/
lemma avg_variance (he : n = h + k) :
    ∑ i, (deck he l i).variance f ≤ rounds n k l * (4 * (k + 1 : ℝ)) * ∑ z, f z ^ 2 := by
  let b : ℝ := rounds n k l * (4 * (k + 1 : ℝ))
  apply le_of_mul_le_mul_left _
    (show 0 < (Fintype.card (Lane n l) : ℝ) by exact_mod_cast Fintype.card_pos)
  rw [mul_sum]
  simp_rw [variance_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ w ∈ univ.erase 0, b * cf f w ^ 2 := by
      refine sum_le_sum fun w hw => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((short_deck he).choose_spec w (mem_erase.mp hw).1)
        (sq_nonneg _)
    _ ≤ ∑ w, b * cf f w ^ 2 := by
      unfold b
      exact sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => by positivity)
    _ = _ := by rw [← mul_sum, energy, mul_left_comm]

theorem best_variance
    {A : Type} [Fintype A]
    (he : n = h + k) (fs : A → Lane n l → ℝ)
    (hm : ∀ i, ∑ a, m.variance (fs a) ≤ ∑ a, (deck he l i).variance (fs a))
    : ∑ a, m.variance (fs a) ≤ (4 * (k + 1 : ℝ)) * ∑ a, ∑ z, fs a z ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (rounds n k l : ℝ) by exact_mod_cast (NeZero.pos _))
  calc
    _ = ∑ _ : Fin (rounds n k l), ∑ a, m.variance (fs a) := by simp
    _ ≤ _ := by
      apply (sum_le_sum fun i _ => hm i).trans
      rw [sum_comm, ← mul_assoc, mul_sum]
      exact sum_le_sum fun _ _ => avg_variance _ he

end OAI.NumberTheory.HeckeWeil.Flats.Press.Mix
