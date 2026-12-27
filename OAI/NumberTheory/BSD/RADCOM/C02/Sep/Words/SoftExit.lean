module

public import OAI.NumberTheory.HeckeWeil.AR.WBT
public import Mathlib.Tactic.FieldSimp

/-! Spectral tails from an order bound and a metric Poincaré inequality.
    This argument operates in the weak lattice itself. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.SoftExit
open scoped unitInterval
variable {X : Type*} [WBT X] {x y : X} {t η s : ℝ}

def crest (x y : X) (t : ℝ) := shift x (-t) ⊔ y
def trough (x y : X) (t : ℝ) := shift x t ⊓ y

lemma same (a : X) (u : I) : chord a a u = a := by
  apply dist_eq_zero.mp
  rw [dist_chord_left, dist_self, mul_zero]

lemma crest_anti (x y : X) : Antitone (crest x y) :=
  fun _ _ h => sup_le_sup (monotone_shift x (neg_le_neg h)) le_rfl

lemma trough_mono (x y : X) : Monotone (trough x y) :=
  fun _ _ h => inf_le_inf (monotone_shift x h) le_rfl

lemma crest_conv (x y : X) (a b : ℝ) (u : I) :
    crest x y ((1 - (u : ℝ)) * a + u * b) ≤ chord (crest x y a) (crest x y b) u := by
  apply sup_le
  · have h := chord_mono (show shift x (-a) ≤ crest x y a from le_sup_left)
      (show shift x (-b) ≤ crest x y b from le_sup_left) u
    rwa [chord_shift, same, show (1 - (u : ℝ)) * -a + u * -b = -((1 - (u : ℝ)) * a + u * b) by ring] at h
  · simpa only [same] using chord_mono (show y ≤ crest x y a from le_sup_right)
      (show y ≤ crest x y b from le_sup_right) u

lemma trough_conc (x y : X) (a b : ℝ) (u : I) :
    chord (trough x y a) (trough x y b) u ≤ trough x y ((1 - (u : ℝ)) * a + u * b) := by
  apply le_inf
  · have h := chord_mono (show trough x y a ≤ shift x a from inf_le_left)
      (show trough x y b ≤ shift x b from inf_le_left) u
    rwa [chord_shift, same] at h
  · simpa only [same] using chord_mono (show trough x y a ≤ y from inf_le_right)
      (show trough x y b ≤ y from inf_le_right) u

lemma step {a b c : ℝ} (ab : a < b) (bc : b ≤ c) :
    ∃ u : I, (u : ℝ) = (c - b) / (c - a) ∧ (1 - (u : ℝ)) * c + u * a = b := by
  have p := sub_pos.mpr (ab.trans_le bc)
  refine ⟨⟨_, div_nonneg (sub_nonneg.mpr bc) p.le, (div_le_one p).mpr (by linarith)⟩, rfl, ?_⟩
  dsimp only
  field_simp
  ring

lemma band (x y : X) {a b c : ℝ} (ab : a < b) (bc : b ≤ c) :
    dist (crest x y b) (crest x y c) ≤ (c - b) / (c - a) * dist (crest x y a) y ∧
    dist (trough x y b) (trough x y c) ≤ (c - b) / (c - a) * dist (trough x y a) y := by
  obtain ⟨u, hu, eq⟩ := step ab bc
  constructor
  · have h := crest_conv x y c a u
    rw [eq] at h
    rw [dist_comm, ← hu]
    refine (dist_mono_left (crest_anti x y bc) h).trans ?_
    rw [dist_comm, dist_chord_left]
    exact mul_le_mul_of_nonneg_left (by
      rw [dist_comm _ y]
      exact dist_mono_right le_sup_right (crest_anti x y (ab.le.trans bc))) u.property.1
  · have h := trough_conc x y c a u
    rw [eq] at h
    rw [← hu]
    refine (dist_mono_right h (trough_mono x y bc)).trans ?_
    rw [dist_chord_left, dist_comm (trough x y c)]
    exact mul_le_mul_of_nonneg_left
      (dist_mono_left (trough_mono x y (ab.le.trans bc)) inf_le_right) u.property.1

lemma inside {a b c d : X} (ab : a ≤ b) (ac : a ≤ c) (bd : b ≤ d) (cd : c ≤ d) :
    dist b c ≤ dist a d := by
  rw [← dist_inf_sup]
  exact (dist_mono_right (le_inf ab ac) (inf_le_left.trans le_sup_left)).trans
    (dist_mono_left (ab.trans le_sup_left) (sup_le bd cd))

lemma move {z : X} (h : shift x (-η) ≤ z) (k : z ≤ shift x η)
    (e : 0 ≤ η) (s t : ℝ) (hs : s < t - η) :
    dist (crest x y t) (crest z y t) ≤ 2 * η / (t + η - s) * dist (crest x y s) y ∧
    dist (trough x y t) (trough z y t) ≤ 2 * η / (t + η - s) * dist (trough x y s) y := by
  have b := band x y hs (show t - η ≤ t + η by linarith)
  rw [show t + η - (t - η) = 2 * η by ring] at b
  constructor
  · rw [dist_comm (crest x y (t - η))] at b
    refine le_trans (inside (crest_anti x y (show t ≤ t + η by linarith)) ?_
      (crest_anti x y (show t - η ≤ t by linarith)) ?_) b.1
    · apply sup_le_sup _ le_rfl
      simpa only [shift_shift, show -η + -t = -(t + η) by ring] using shift_mono (-t) h
    · apply sup_le_sup _ le_rfl
      simpa only [shift_shift, show η + -t = -(t - η) by ring] using shift_mono (-t) k
  · refine le_trans (inside (trough_mono x y (show t - η ≤ t by linarith)) ?_
      (trough_mono x y (show t ≤ t + η by linarith)) ?_) b.2
    · apply inf_le_inf _ le_rfl
      simpa only [shift_shift, show -η + t = t - η by ring] using shift_mono t h
    · apply inf_le_inf _ le_rfl
      simpa only [shift_shift, show η + t = t + η by ring] using shift_mono t k

lemma gain_up (x y : X) (ht : 0 ≤ t) :
    dist x (crest x y t) ^ 2 + dist (crest x y t) y ^ 2 ≤ dist x y ^ 2 := by
  let w := crest x y t
  have l : y ≤ w := le_sup_right
  have r : w ≤ x ⊔ y := sup_le_sup (shift_le _ (neg_nonpos.mpr ht)) le_rfl
  have f : x ⊔ w = x ⊔ y := le_antisymm (sup_le le_sup_left r) (sup_le_sup le_rfl l)
  have a := dist_sq_rectangle x w
  have b := dist_sq_rectangle x y
  rw [dist_inf_eq_sup, f] at a
  rw [dist_inf_eq_sup] at b
  have d := dist_sq_chain l r
  rw [dist_comm y w] at d
  change dist x w ^ 2 + dist w y ^ 2 ≤ _
  linarith only [a, b, d]

lemma gain_down (x y : X) (ht : 0 ≤ t) :
    dist x (trough x y t) ^ 2 + dist (trough x y t) y ^ 2 ≤ dist x y ^ 2 := by
  let w := trough x y t
  have l : x ⊓ y ≤ w := inf_le_inf (le_shift _ ht) le_rfl
  have r : w ≤ y := inf_le_right
  have f : x ⊓ w = x ⊓ y := le_antisymm (inf_le_inf le_rfl r) (le_inf inf_le_left l)
  have a := dist_sq_rectangle x w
  have b := dist_sq_rectangle x y
  rw [← dist_inf_eq_sup', f] at a
  rw [← dist_inf_eq_sup'] at b
  change dist x w ^ 2 + dist w y ^ 2 ≤ _
  linarith only [a, b, dist_sq_chain l r]

variable {ι : Type*} {L : ℝ}

/-- A fixed center with a comparison estimate. A nearest fixed point
and the metric Poincaré inequality give this by the triangle inequality. -/
structure Center (x y : X) (G : ι → X → X) (η L : ℝ) : Prop where
  low (i) : shift x (-η) ≤ G i x
  high (i) : G i x ≤ shift x η
  upper (i t) : G i (crest x y t) = crest (G i x) y t
  lower (i t) : G i (trough x y t) = trough (G i x) y t
  compare (w : X) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i, dist w (G i w) ≤ r) :
    dist x y ≤ dist x w + L * r

lemma from_gain {w : X} {r : ℝ} (h : dist x w ^ 2 + dist w y ^ 2 ≤ dist x y ^ 2)
    (k : dist x y ≤ dist x w + r) :
    dist w y ^ 2 ≤ 2 * dist x y * r := by
  nlinarith only [h, sq_nonneg (dist x y - dist x w),
    mul_nonneg (dist_nonneg : 0 ≤ dist x y) (sub_nonneg.mpr k)]

variable {G : ι → X → X} (H : Center x y G η L)
include H in
lemma tail_step (e : 0 ≤ η) (hs : s < t - η) (ht : 0 ≤ t) :
    dist (crest x y t) y ^ 2 ≤
      2 * dist x y * (L * (2 * η / (t + η - s) * dist (crest x y s) y)) ∧
    dist (trough x y t) y ^ 2 ≤
      2 * dist x y * (L * (2 * η / (t + η - s) * dist (trough x y s) y)) := by
  have p : 0 < t + η - s := by linarith
  constructor
  · apply from_gain (gain_up x y ht)
    refine H.compare _ _ (by positivity) fun i => ?_
    rw [H.upper]; exact (move (H.low i) (H.high i) e s t hs).1
  · apply from_gain (gain_down x y ht)
    refine H.compare _ _ (by positivity) fun i => ?_
    rw [H.lower]; exact (move (H.low i) (H.high i) e s t hs).2

lemma half_step {A B D : ℝ} (e : 0 ≤ η) (l : 0 ≤ L) (p : 0 < t) (b : 0 ≤ B)
    (a : 0 ≤ D) (u : A ^ 2 ≤ 2 * D * (L * (2 * η / (t + η - t / 2) * B))) :
    (t * A) ^ 2 ≤ (16 * L * η * D) * (t / 2 * B) := by
  have q : 2 * η / (t + η - t / 2) ≤ 4 * η / t := by
    rw [div_le_div_iff₀ (by linarith : 0 < t + η - t / 2) p]
    nlinarith
  rw [mul_pow]
  calc
    _ ≤ t ^ 2 * (2 * D * (L * (4 * η / t * B))) := by gcongr; exact u.trans (by gcongr)
    _ = _ := by field_simp; ring

lemma both_tail {A B D : ℝ} (d : 0 ≤ D)
    (u : (t * A) ^ 2 ≤ D * (t / 2 * B)) (k : t / 2 * B ≤ D) : t * A ≤ D :=
  le_of_sq_le_sq (u.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left k d)) d

include H in
theorem tails (e : 0 < η) (l : 1 ≤ L) (ht : 0 < t) :
    t * dist (crest x y t) y ≤ 16 * L * η * dist x y ∧
    t * dist (trough x y t) y ≤ 16 * L * η * dist x y := by
  have lp : 0 < L := zero_lt_one.trans_le l
  have small (r : ℝ) (hr : 0 < r) (hr' : r ≤ 2 * η) :
      r * dist (crest x y r) y ≤ 16 * L * η * dist x y ∧
      r * dist (trough x y r) y ≤ 16 * L * η * dist x y := by
    have d : r ≤ 16 * L * η := hr'.trans (mul_le_mul_of_nonneg_right (by linarith) e.le)
    constructor
    · exact mul_le_mul d (le_of_sq_le_sq
        ((le_add_of_nonneg_left (sq_nonneg _)).trans (gain_up x y hr.le)) dist_nonneg)
        dist_nonneg (by positivity)
    · exact mul_le_mul d (le_of_sq_le_sq
        ((le_add_of_nonneg_left (sq_nonneg _)).trans (gain_down x y hr.le)) dist_nonneg)
        dist_nonneg (by positivity)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / η) (by norm_num : (1 : ℝ) < 2)
  have bd := ((div_lt_iff₀ e).mp hn).le
  clear hn
  induction n generalizing t with
  | zero =>
    rw [pow_zero, one_mul] at bd
    exact small t ht (by linarith)
  | succ n ih =>
    rw [pow_succ] at bd
    by_cases h : t ≤ 2 * η
    · exact small t ht h
    have prev := ih (t := t / 2) (by positivity) (by linarith)
    have h := tail_step H e.le (show t / 2 < t - η by linarith) ht.le
    exact ⟨both_tail (by positivity)
      (half_step e.le lp.le ht dist_nonneg dist_nonneg h.1) prev.1,
      both_tail (by positivity) (half_step e.le lp.le ht dist_nonneg dist_nonneg h.2) prev.2⟩

include H in
theorem clip_loss (e : 0 < η) (l : 1 ≤ L) (ht : 0 < t) :
    t * dist x ((x ⊓ shift y t) ⊔ shift y (-t)) ≤ 32 * L * η * dist x y := by
  have b := tails H e l ht
  have q := dist_sup_right_le x (x ⊓ shift y t) (shift y (-t))
  have p := dist_triangle x (x ⊔ shift y (-t)) ((x ⊓ shift y t) ⊔ shift y (-t))
  rw [dist_comm x (x ⊓ shift y t), dist_inf_eq_sup, ← dist_shift (shift y t) _ (-t),
    shift_sup, shift_shift, add_neg_cancel, shift_zero, dist_comm y] at q
  rw [← dist_inf_eq_sup', ← dist_shift (x ⊓ shift y (-t)) _ t,
    shift_inf, shift_shift, neg_add_cancel, shift_zero] at p
  unfold crest trough at b
  linarith only [b.1, b.2, mul_le_mul_of_nonneg_left p ht.le, mul_le_mul_of_nonneg_left q ht.le]

end OAI.NumberTheory.HeckeWeil.AR.SoftExit
