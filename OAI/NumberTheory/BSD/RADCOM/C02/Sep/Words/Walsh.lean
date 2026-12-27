module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Hall

/-! Four generators control every row operation on an arbitrary Hall point.
The repeated Walsh transform is charged, while the transform on the
fresh copy register is free. We use the three-shear identity from
C05.Perm.Walsh for transposition. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WalshCost
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall Permutations Real SlotsLA
variable {D : ℕ} [NeZero D] {H : Hall} {i : Slots}
local notation "F" => fins D

variable (w : Words D) [NeZero w.m]

def phaseAt (a : Mask w.m) (t : Fin D) : ZMod 2 := ∑ j, a j * w.equiv t j

omit [NeZero D] [NeZero w.m] in
lemma allPhases (r t : Fin D) : phaseAt w (w.equiv r) t = w.bit r t :=
  rfl

def gate (σ : Equiv.Perm (Fin w.m)) : Gate D :=
  relabel ℚ (((w.equiv).trans (Equiv.arrowCongr σ.symm (Equiv.refl _))).trans (w.equiv).symm)

omit [NeZero D] [NeZero w.m] in
lemma act_gate (σ : Equiv.Perm (Fin w.m)) (a : Mask w.m) :
    (signGate (phaseAt w a)).trans (gate w σ) =
      (gate w σ).trans (signGate (phaseAt w (a ∘ σ))) := by
  refine LinearEquiv.ext fun v => funext fun j => ?_
  let e := ((w.equiv).trans (Equiv.arrowCongr σ.symm (Equiv.refl _))).trans (w.equiv).symm
  change phase (phaseAt w a (e.symm j)) * v (e.symm j) =
    phase (phaseAt w _ j) * v (e.symm j)
  congr 2
  refine Fintype.sum_equiv σ.symm _ _ fun t => ?_
  simp [e]

/-- A phase on bit 0, even and odd index halving gates, and the Walsh transform. -/
def menu : Fin 4 → Gate D :=
  ![signGate (phaseAt w (bit w.m)), gate w (shrink w.m 0).symm, gate w (shrink w.m 1).symm, w.walsh]

lemma phase_control (x : H.Pt ((F).prod i)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ j, cost x (menu w j) ≤ r) (a : Mask w.m) :
    cost x (signGate (phaseAt w a)) ≤ 13 * √w.m * r := by
  refine Menu.bound (cost := fun a => cost x (signGate (phaseAt w a))) ?_ a
  refine ⟨hr, fun _ => dist_nonneg, ?_, ?_, test 0, ?_⟩
  · intro a b
    change dist x (z (phaseAt w (a + b)) x) ^ 2 ≤ _
    rw [show phaseAt w (a + b) = phaseAt w a + phaseAt w b by
           ext1 j; simp [phaseAt, add_mul, Finset.sum_add_distrib]]
    exact zsub ..
  · rw [show phaseAt w 0 = 0 by ext1 j; simp [phaseAt]]
    exact dist_eq_zero.mpr (zzero x).symm
  · intro b a
    have e : cost x (gate w (shrink w.m b).symm) ≤ r := by
      fin_cases b
      · exact test 1
      · exact test 2
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ((conj x _ _ _
      (act_gate w (shrink w.m b).symm a)).trans (mul_le_mul_of_nonneg_left e (by norm_num))))

lemma swap_control (x : H.Pt ((F).prod i)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ j, cost x (menu w j) ≤ r) :
    H.dp F F i (transpose D) x ≤ 41 * √w.m * r := by
  let y := H.ap F x
  have d : cost y w.diagonal ≤ 13 * √w.m * r := by
    refine cost_local _ _ (by positivity) (fun j => ?_)
    simpa only [Function.comp_apply, funext (allPhases w j)] using phase_control w x hr test (w.equiv j)
  have b : cost y w.rowH ≤ r := cost_local x _ hr (fun _ => test 3)
  have c : cost y w.copyH = 0 := copy_fix x _
  have s : 1 ≤ √w.m := one_le_sqrt.mpr (by exact_mod_cast NeZero.pos w.m)
  have v := mul_le_mul_of_nonneg_right s hr
  have a₁ := (abs_le.mp (conj y _ _ _ w.copy_conj)).1
  have a₂ := (abs_le.mp (conj y _ _ _ w.row_conj)).1
  change cost y (transpose D) ≤ _
  rw [← w.swap]
  refine (cost_tri ..).trans ((add_le_add le_rfl (cost_tri ..)).trans ?_)
  linarith only [v, a₁, a₂, b, c, d]

theorem poincare (x : H.Pt ((F).prod i)) {r : ℝ} (hr : 0 ≤ r)
    (test : ∀ j, cost x (menu w j) ≤ r) (g : Gate D) :
    cost x g ≤ 82 * √w.m * r := by
  exact (H.dist_act_le D g x).trans (by linear_combination 2 * swap_control w x hr test)

end OAI.NumberTheory.BSD.RADCOM.WalshCost
