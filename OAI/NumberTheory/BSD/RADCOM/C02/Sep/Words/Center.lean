module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Walsh
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.SoftExit

/-! Apply SoftExit to the four explicit row operators. Only the Hall
circumcenter inside an invariant interval is used. For a test point
outside that interval, clipping to it can only improve its distances
to the orbit. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WalshCost
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real SlotsLA
variable {D : ℕ} [NeZero D] {H : Hall} {i : Slots}
local notation "F" => fins D

variable (w : Words D) [NeZero w.m] (x : H.Pt ((fins D).prod i))

def moves (j : Fin 4) : H.Pt ((F).prod i) → H.Pt ((F).prod i) :=
  H.act F (menu w j)

theorem four_center (cap : Capped x) {η : ℝ}
    (ho : ∀ j, shift x (-η) ≤ moves w j x ∧ moves w j x ≤ shift x η) :
    ∃ y, Capped y ∧ H.Passive y ∧
      dist x y ≤ 2 * H.dp F F i (transpose D) x ∧
      SoftExit.Center x y (moves w) η (82 * √w.m) := by
  obtain ⟨a, b, ha, hb⟩ := cap
  obtain ⟨y, hy, p, minimal⟩ := circumcenter
    (fun g => (H.actRow F g).anchor_eq a) (fun g => (H.actRow F g).anchor_eq b)
    (b := x) ⟨ha, hb⟩
  have lim : dist x y ≤ 2 * H.dp F F i (transpose D) x := by
    rw [dist_comm]
    exact minimal x ⟨ha, hb⟩ _ fun g => (dist_comm ..).trans_le (H.dist_act_le D g x)
  refine ⟨y, ⟨a, b, hy⟩, p, lim, fun j => (ho j).1, fun j => (ho j).2, ?_, ?_, ?_⟩
  · intro j t
    rw [moves, SoftExit.crest, SoftExit.crest, (H.actRow _ _).sup,
      (H.actRow _ _).shift_eq, p.act]
  · intro j t
    rw [moves, SoftExit.trough, SoftExit.trough, (H.actRow _ _).inf,
      (H.actRow _ _).shift_eq, p.act]
  · intro z r hr hd
    let u := (z ⊓ anchor b) ⊔ anchor a
    have hu : u ∈ Set.Icc (anchor a) (anchor b) :=
      ⟨le_sup_right, sup_le inf_le_right (ha.trans hb)⟩
    rw [dist_comm x y]
    refine minimal u hu _ fun g => ?_
    have ha' := (H.actRow F g).mono ha
    have hb' := (H.actRow F g).mono hb
    rw [(H.actRow F g).anchor_eq] at ha' hb'
    change dist (H.act F g x) ((z ⊓ anchor b) ⊔ anchor a) ≤ _
    have a1 := dist_sup_right_le (H.act F g x) (z ⊓ anchor b) (anchor a)
    have a2 := dist_inf_right_le (H.act F g x) z (anchor b)
    rw [sup_eq_left.mpr ha'] at a1
    rw [inf_eq_left.mpr hb'] at a2
    exact a1.trans (a2.trans ((dist_triangle _ (H.act F g z) _).trans
      (add_le_add ((H.actRow F g).dist_eq x z).le
        ((dist_comm ..).trans_le (poincare w z hr hd g)))))

/-- Clipping around the passive center retains at least three quarters
of the original transpose displacement. -/
theorem clipped (cap : Capped x) {η t : ℝ} (e : 0 < η) (ht : 512 * (82 * √w.m) * η ≤ t)
    (ho : ∀ j, shift x (-η) ≤ moves w j x ∧ moves w j x ≤ shift x η) :
    ∃ y, Capped y ∧ H.Passive y ∧
      0.75 * H.dp F F i (transpose D) x ≤
        H.dp F F i (transpose D) ((x ⊓ shift y t) ⊔ shift y (-t)) := by
  obtain ⟨y, cy, py, d, k⟩ := four_center w x cap ho
  have sm : 1 ≤ √w.m := one_le_sqrt.mpr (by exact_mod_cast NeZero.pos w.m)
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have b := SoftExit.clip_loss k e (by linarith) tp
  let z := (x ⊓ shift y t) ⊔ shift y (-t)
  have loss : 16 * dist x z ≤ dist x y := by
    apply le_of_mul_le_mul_left _ tp
    linear_combination 16 * b + dist x y * ht
  refine ⟨y, cy, py, ?_⟩
  linarith only [loss, d, H.dp_sub_le F (transpose D) x z]

end OAI.NumberTheory.BSD.RADCOM.WalshCost
