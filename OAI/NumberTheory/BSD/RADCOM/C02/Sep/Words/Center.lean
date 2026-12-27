module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Walsh
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.SoftExit

/-! A one-step clipping bound from the four explicit row operators. -/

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

/-- The order projection of the center about x is almost fixed.
Apply the circumradius bound at that projection to control the
opposite projection, which clips x around the passive center. -/
theorem clipped (cap : Capped x) {η t : ℝ} (e : 0 < η) (ht : 1024 * (82 * √w.m) * η ≤ t)
    (ho : ∀ j, shift x (-η) ≤ moves w j x ∧ moves w j x ≤ shift x η) :
    ∃ y, Capped y ∧ H.Passive y ∧
      0.75 * H.dp F F i (transpose D) x ≤
        H.dp F F i (transpose D) ((x ⊓ shift y t) ⊔ shift y (-t)) := by
  obtain ⟨a, b, ha, hb⟩ := cap
  obtain ⟨y, hy, p, minimal⟩ := circumcenter
    (fun g => (H.actRow F g).anchor_eq a) (fun g => (H.actRow F g).anchor_eq b)
    (b := x) ⟨ha, hb⟩
  have lim : dist x y ≤ 2 * H.dp F F i (transpose D) x := by
    rw [dist_comm]
    exact minimal x ⟨ha, hb⟩ _ fun g => (dist_comm ..).trans_le (H.dist_act_le D g x)
  have sm : 1 ≤ √w.m := one_le_sqrt.mpr (by exact_mod_cast NeZero.pos w.m)
  have st : η < t := by nlinarith
  have tp := e.trans st
  let z := SoftExit.tube x y t
  let r := 2 * η / (t + η) * dist x y
  -- Test the circumradius at z. The four generators move z much less
  -- than x, and z lies in the same interval as x and the center.
  have small (i) : cost z (menu w i) ≤ r := by
    unfold cost z SoftExit.tube
    rw [(H.actRow _ _).sup, (H.actRow _ _).inf, (H.actRow _ _).shift_eq,
      (H.actRow _ _).shift_eq, p.act]
    exact SoftExit.move (ho i).1 (ho i).2 e.le st
  have c := SoftExit.between (x := x) (y := y) tp.le
  have hz : z ∈ Set.Icc (anchor a) (anchor b) :=
    ⟨(le_inf ha hy.1).trans c.1, c.2.trans (sup_le hb hy.2)⟩
  have h : dist x y ≤ dist x z + 82 * √w.m * r := by
    rw [dist_comm x y]
    refine minimal z hz _ fun g => (dist_triangle _ (H.act F g z) _).trans (add_le_add ?_ ?_)
    · exact ((H.actRow _ _).dist_eq x z).le
    · rw [dist_comm]
      exact poincare w z (show 0 ≤ r by unfold r; positivity) small g
  have step : 512 * (82 * √w.m) * r ≤ dist x y := by
    unfold r
    rw [← mul_assoc, ← mul_div_assoc]
    exact mul_le_of_le_one_left dist_nonneg ((div_le_one (by positivity)).mpr (by linarith))
  -- The loss in squared distance is at most twice the radius times the error.
  have loss : 16 * dist x (SoftExit.tube y x t) ≤ dist x y := by
    have d := SoftExit.gain (x := x) (y := y) tp.le
    apply le_of_sq_le_sq _ dist_nonneg
    unfold z at h
    nlinarith only [d, sq_nonneg (dist x y - dist x (SoftExit.tube x y t)),
      mul_le_mul_of_nonneg_left h (dist_nonneg : 0 ≤ dist x y),
      mul_le_mul_of_nonneg_left step (dist_nonneg : 0 ≤ dist x y)]
  refine ⟨y, ⟨a, b, hy⟩, p, ?_⟩
  change 0.75 * H.dp F F i (transpose D) x ≤ H.dp F F i (transpose D) (SoftExit.tube y x t)
  linear_combination H.dp_sub_le F (transpose D) x (SoftExit.tube y x t) + (loss + lim) / 8

end OAI.NumberTheory.BSD.RADCOM.WalshCost
