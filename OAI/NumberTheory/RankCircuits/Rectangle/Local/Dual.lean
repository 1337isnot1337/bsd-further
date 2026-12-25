/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Annex

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable
  {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

namespace Pane
variable {P} (D : P.Pane) {ι : Type}

lemma socle (Y : Submodule P.R P.R)
    (hp : ∀ y ∈ Y, (p.val : P.R) * y ∈ D.ideal)
    (hu : ∀ y ∈ Y, P.u * y ∈ D.ideal) : rix D.ideal Y ≤ P.q := by
  obtain ⟨k, d⟩ := D
  dsimp only [ideal] at hp hu ⊢
  rcases k with _ | k
  · rw [pow_zero]
    exact (rix_of_le (fun y _ => box_of_dvd _ (one_dvd y))).le.trans P.q_gt.le
  rcases d with _ | d
  · rw [pow_zero]
    exact (rix_of_le (fun y _ => box_of_dvd_right _ (one_dvd y))).le.trans P.q_gt.le
  let I (i j : ℕ) := box ((p.val : P.R) ^ i) (P.u ^ j)
  -- Cancelling p and u puts Y in the intersection of the two larger ideals.
  have mem : Y ≤ I k (d + 1) ⊓ I (k + 1) d := by
    intro y hy
    have a := hp y hy
    have b := hu y hy
    rw [pow_succ', box_comm, (P.baseBi.pow (d + 1)).symm.box_cancel, box_comm] at a
    rw [pow_succ' P.u, (P.baseBi.symm.pow (k + 1)).symm.box_cancel] at b
    exact ⟨a, b⟩
  have strip (i : ℕ) : rix (I i (d + 1)) (I i d) = P.q ^ i := by
    unfold I
    rw [pow_succ, (P.baseBi.powers i d).rix_box_mul, mult_comm,
      P.baseBi.symm.mult_pow, mult_comm, P.baseMult]
  have join : I k (d + 1) ⊔ I (k + 1) d = I k d := by
    apply le_antisymm
    · exact sup_le (box_mono dvd_rfl (pow_dvd_pow _ (Nat.le_succ d)))
        (box_mono (pow_dvd_pow _ (Nat.le_succ k)) dvd_rfl)
    exact box_le (Submodule.mem_sup_left (box_left _ _))
      (Submodule.mem_sup_right (box_right _ _))
  -- The full strip has index q^(k+1). Above the intersection the index is q^k.
  have inside : I (k + 1) (d + 1) ≤ I k (d + 1) ⊓ I (k + 1) d :=
    le_inf (box_mono (pow_dvd_pow _ (Nat.le_succ k)) dvd_rfl)
      (box_mono dvd_rfl (pow_dvd_pow _ (Nat.le_succ d)))
  have eq := rix_mul inside inf_le_right
  rw [rix_inf, ← rix_sup (I k (d + 1)), join, strip, strip, pow_succ'] at eq
  have size := mul_right_cancel₀ (pow_ne_zero k P.q_ne) eq
  exact (rix_le (size.trans_ne P.q_ne) le_rfl mem).trans size.le

variable [Fintype ι] {X Y : Subspace P ι}

def dual (X : Subspace P ι) : Subspace P ι where
  carrier := {r | ∀ x ∈ X, r ⬝ᵥ x ∈ D.ideal}
  zero_mem' _ _ := by rw [zero_dotProduct]; exact zero_mem _
  add_mem' h k _ m := by rw [add_dotProduct]; exact add_mem (h _ m) (k _ m)
  smul_mem' s _ h _ m := by rw [smul_dotProduct]; exact D.ideal.smul_mem _ (h _ m)

lemma in_dual {r} : r ∈ D.dual X ↔ ∀ x ∈ X, r ⬝ᵥ x ∈ D.ideal := Iff.rfl

lemma dual_anti (h : X ≤ Y) : D.dual Y ≤ D.dual X :=
  fun _ k _ m => k _ (h m)

lemma dual_flip : X ≤ D.dual Y ↔ Y ≤ D.dual X :=
  ⟨fun h _ y _ x => by rw [dotProduct_comm]; exact h x _ y,
   fun h _ y _ x => by rw [dotProduct_comm]; exact h x _ y⟩

lemma floor_dual (X : Subspace P ι) : D.floor ι ≤ D.dual X :=
  fun _ h _ _ => sum_mem fun _ _ => D.ideal.mul_mem_right _ (mem_lanes.mp h _)

lemma dual_floor : D.dual (D.floor ι) = ⊤ :=
  top_unique (D.dual_flip.mpr (D.floor_dual _))

lemma dual_top : D.dual (⊤ : Subspace P ι) = D.floor ι := by
  classical

  refine le_antisymm (fun r h => mem_lanes.mpr fun i => ?_) (D.floor_dual _)
  simpa using h (Pi.single i 1) Submodule.mem_top

lemma dual_step {x} (h : Step X x) : rix (D.dual (annex X x)) (D.dual X) ≤ P.q := by
  let f : (ι → P.R) →ₗ[P.R] P.R := dotProductBilin P.R P.R x
  have e (s : ι → P.R) : f s = s ⬝ᵥ x := dotProduct_comm ..
  have kill (c : P.R) (k : c • x ∈ X) : ∀ y ∈ (D.dual X).map f, c*y ∈ D.ideal := by
    rintro _ ⟨s,hs,rfl⟩
    rw [e, ← smul_eq_mul, ← dotProduct_smul]
    exact hs _ k
  suffices rix (D.dual (annex X x)) (D.dual X) = rix D.ideal ((D.dual X).map f) from
    this.le.trans (D.socle _ (kill _ h.p) (kill _ h.u))
  rw [← rix_comap]
  apply rix_congr
  intro s hs
  rw [Submodule.mem_comap, e]
  constructor
  · exact fun k => k _ (annex_le.mp le_rfl).2
  · intro k
    change annex X x ≤ Submodule.comap (dotProductBilin P.R P.R s) D.ideal
    exact annex_le.mpr ⟨fun y hy => hs y hy, k⟩

lemma dual_le (h : D.floor ι ≤ X) (k : X ≤ Y) :
    rix (D.dual Y) (D.dual X) ≤ rix X Y := by
  refine D.induct (fun A B => rix (D.dual B) (D.dual A) ≤ rix A B)
    (fun _ _ => by simp [rix_of_le]) ?_ h k
  intro A x B h s b ih
  have a : A ≤ annex A x := le_sup_left
  rw [← rix_mul a b, s.rix_annex, mul_comm,
    ← rix_mul (D.dual_anti b) (D.dual_anti a)]
  exact Nat.mul_le_mul ih (D.dual_step s)

lemma rix_dual_top (h : D.floor ι ≤ X) : rix (D.dual X) ⊤ = rix (D.floor ι) X := by
  have a := D.dual_le le_rfl h
  have b := D.dual_le h le_top
  rw [D.dual_floor] at a
  rw [D.dual_top] at b
  -- The two index bounds multiply to equality on the whole interval.
  refine le_antisymm a ?_
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero (D.finite le_rfl (D.dual X)))
  rw [rix_mul (D.floor_dual X) le_top, ← rix_mul h le_top, mul_comm (rix (D.floor ι) X)]
  exact Nat.mul_le_mul_right _ b

lemma rix_dual (h : D.floor ι ≤ X) (k : X ≤ Y) :
    rix (D.dual Y) (D.dual X) = rix X Y := by
  apply mul_right_cancel₀ (D.finite (D.floor_dual X) ⊤)
  rw [rix_mul (D.dual_anti k) le_top, D.rix_dual_top (h.trans k), D.rix_dual_top h,
    mul_comm, rix_mul h k]

lemma dual_dual (h : D.floor ι ≤ X) : D.dual (D.dual X) = X := by
  have a : X ≤ D.dual (D.dual X) := D.dual_flip.mpr le_rfl
  refine le_antisymm (rix_one.mp ?_) a
  rw [← D.rix_dual h a]
  exact rix_of_le (D.dual_flip.mpr le_rfl)

lemma len_dual (h : D.floor ι ≤ X) (k : X ≤ Y) :
    P.len (D.dual Y) (D.dual X) = P.len X Y := by rw [len,len,D.rix_dual h k]

end Pane
end OAI.NumberTheory.RankCircuits.WPrism
