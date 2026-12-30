/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Sonar
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Runoff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

open Fiber

variable {p q l : Primes}

lemma transfer_det (i) : (Hecke.transfer l i).det = uniformizer l := by
  cases i <;> simp [Hecke.transfer, Hecke.alpha, Hecke.beta]

namespace Bay
variable (b : Bay p)

lemma in_alt (ne : q ≠ l) {x : b.H} (hx : Inert q x) :
    Hec l (Hec l x) - (l.val + 1) • (l.val + 1) • x ∈ Alt q b.H := by
  have cnt (y : b.H) : (l.val+1) • y = ∑ _ : Option (Fin l.val), y := by simp
  rw [Hec_formula, Hec_formula, cnt x, cnt, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (Alt q b.H).sum_mem fun j _ => ?_
  let z := (GL2.scalar (uniformizer l))⁻¹
  have zfix : hereG l z • x = x := by
    rw [map_inv, inv_smul_eq_iff]
    exact (x.centered _ (Zq_mem_center l)).symm
  have d := Alt.diff (g := hereG l (Hecke.transfer l i * Hecke.transfer l j * z))
    (evG_hereG_ne ne _) ?_ hx
  · rwa [map_mul, map_mul, mul_smul, zfix, mul_smul] at d
  intro r
  by_cases h : r = l
  · subst r
    simp [transfer_det, z, sq]
  · simp [h]

private lemma alt_smul {x : b.H} (hx : x ∈ Alt q b.H) (a : ℤ_[p]) :
    a • x ∈ Alt q b.H :=
  Alt.map hx (a • (1 : End ℤ_[p] b.H)) (fun g y => (smul_comm g a y).symm)
    (fun g y => (smul_comm g a y).symm)

-- Modulo Alt, H_l² acts by (l + 1)² on inertia invariants when l ≠ q.
private lemma alt_of_deviation (ne : q ≠ l) {t : ℤ_[p]}
    (hu : IsUnit (t ^ 2 - (l.val + 1 : ℤ_[p]) ^ 2)) {x : b.H}
    (hx : Inert q x) (hy : Hec l x - t • x ∈ Alt q b.H) : x ∈ Alt q b.H := by
  -- Apply H_l + t to the deviation to compare the two squares.
  have he : Hec l (Hec l x - t • x) ∈ Alt q b.H := by
    rw [Hec_formula]
    exact (Alt q b.H).sum_mem fun _ _ => Alt.shift hy _
  have hs := (Alt q b.H).add_mem he (b.alt_smul hy t)
  rw [Hec_sub, Hec_smul, smul_sub, sub_add_sub_cancel] at hs
  have diff := (Alt q b.H).sub_mem (b.in_alt ne hx) hs
  rw [sub_sub_sub_cancel_left] at diff
  have scaled : (t ^ 2 - (l.val + 1 : ℤ_[p]) ^ 2) • x ∈ Alt q b.H := by
    rw [sub_smul, sq, sq, mul_smul, mul_smul, ← Nat.cast_succ,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact diff
  have cancel := b.alt_smul scaled (↑hu.unit⁻¹)
  rw [← mul_smul, IsUnit.val_inv_mul, one_smul] at cancel
  exact cancel

lemma alt {x : b.H} (hx : Inert q x) : x ∈ Alt q b.H := by
  obtain ⟨l, hu, lq, n, hn⟩ := ((b.skews knows).and_eventually
    ((eventually_cofinite_ne q).and x.localized)).exists
  -- Localization gives a power of the deviation killing x.
  induction n generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hn
    rw [hn]
    exact (Alt q b.H).zero_mem
  | succ n ih =>
    rw [pow_succ, End.mul_apply, deviation_apply] at hn
    refine b.alt_of_deviation lq.symm hu hx (ih ?_ hn)
    intro i hi
    rw [smul_sub, ← Hec_smul, smul_comm (loc q i) (b.seed.trFr l), hx i hi]
