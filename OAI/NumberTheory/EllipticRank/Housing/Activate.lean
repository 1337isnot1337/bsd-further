/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.Cert
public import OAI.NumberTheory.EllipticRank.Housing.Weight

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank Wind Apex ACT

variable {e : Env} {S : Stock e.d}

namespace Panel

/-- Contribution per ACT input box, with vertical width omitted. -/
def value (A : Panel e S) :=
  dens (Axis e.d) (Frame.radius e A.z) * ∏ i, A.width (some i)

theorem prod_width (A : Panel e S) :
    ∏ i, A.width (some i) =
      (1 - e.s ^ 4) ^ e.d * (∏ i, A.w i) * ((1 - e.s ^ 4) * e.eps) ^ 6 := by
  simp [Axis, Fintype.prod_sum_type, width, Tag, Finset.prod_mul_distrib, mul_pow]

/-- Even with trimming, nearly enough to cover these slots. -/
theorem Valid.load {P : Piece S} {A : Panel e S} (ha : A.Valid P) (v : e.Valid)
    (i : A.I) (j : A.J) :
    Up (e.s^2) (e.factor * S.weight (A.X i j)) A.value := by
  have hw := (ha.room i j).mul_left v.factor_pos.le
  rw [payload, factor_eq] at hw
  have trim : e.s ^ 4 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(pow_pos v.s_pos _).le, by housing v⟩
  have vol : 0 ≤ ∏ i, A.w i := Finset.prod_nonneg fun i _ => (ha.w_pos v i).le
  have model := trimmed_mass v (Frame.dens v (ha.z_pos v).le) vol trim trim
  unfold value
  rw [prod_width]
  exact (hw.trans model.down).widen (by housing v)

end Panel
namespace Pack

variable (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

abbrev Key := (k : M.K) × (M.A k).T

abbrev Ix := (b : M.Key) × ((M.A b.1).I × (M.A b.1).Pairs b.2)

def X (i : M.Ix) := (M.A i.1.1).X i.2.1 i.2.2.val

theorem claim_eq :
    ∑ᶠ i : M.Ix, Nat.card U * (M.A i.1.1).value =
      ∑ᶠ b : M.Key, ((M.cert h).B b).claim := by
  -- Each box in a block has the same value. Count the column-pair product at once.
  rw [FS.sigma]
  simp only [FS.const, cert, Block.claim, block, Panel.value, Nat.card_prod, Nat.cast_mul,
    mul_assoc]

variable (v : e.Valid) (hf : Fits e S)
include v hf

/-- Total block claims nearly cover the repeated input mass on `M.out.xs`,
measured nominally. -/
theorem load :
    Up (e.s^2) (Nat.card U * (e.factor * S.weight M.out.xs))
      (∑ᶠ b : M.Key, ((M.cert h).B b).claim) := by
  rw [←M.claim_eq h]
  have hc : S.weight M.out.xs ≤ ∑ᶠ i, S.weight (M.X i) := by
    apply hf.weight_cover v
    intro x hx
    obtain ⟨k,hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i,j,hx⟩ := (M.valid k).full x hx
    exact ⟨⟨⟨k,(M.A k).tile j⟩,i,j,rfl⟩,hx⟩
  rw [←mul_finsum]
  apply Up.mul_left _ (by positivity)
  refine Up.of_left ?_ (mul_nonneg v.factor_pos.le (hf.weight_nonneg v _))
    (mul_le_mul_of_nonneg_left hc v.factor_pos.le)
  rw [mul_finsum]
  exact Up.fsum fun i => (M.valid i.1.1).load v i.2.1 i.2.2.val

theorem mass (hh : ∀ d, |h d| ≤ 1) :
    Up (e.s^498) (activationMass e S h)
      (Nat.card U * (e.factor * S.weight Set.univ)) := by
  unfold activationMass
  rw [FS.prod, FS.comm, ←FS.const]
  apply Up.fsum
  intro d
  rw [Stock.weight_univ, mul_finsum]
  exact Up.fsum fun x => ((hf.good v (hh d) x).mass_close v).up

theorem claim (hh : ∀ d, |h d| ≤ 1) {tol : ℝ}
    (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight M.out.xs)) :
    (1 - tol) * Real.log 2 * activationMass e S h ≤ (M.cert h).claim := by
  have covered := (hw.mul_left v.factor_pos.le).mul_left (Nat.cast_nonneg (α := ℝ) (Nat.card U))
  have blocks := ((mass h v hf hh).trans covered).trans (M.load h v hf)
  -- Count the certificate discount as one more trim before converting to a linear bound.
  have loss : 10 ^ 4 * e.s ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by positivity, by housing v⟩
  have total := (Close.trim loss).down.mul blocks
  rw [one_mul] at total
  have budget : 2 * (10 ^ 4 * e.s ^ 2) + e.s ^ 498 + e.s ^ 2 ≤ tol / 2 := by
    housing v [ht]
  have bound := (total.widen (b := tol) (by linarith only [budget])).lower
  unfold Cert.claim
  rw [mul_right_comm, mul_right_comm (1 - 10 ^ 4 * (M.cert h).s.q)]
  exact mul_le_mul_of_nonneg_right bound (Real.log_nonneg (by norm_num))

end Pack

/-- **Panel activation.** If a packed piece leaves sufficiently little
nominal mass of inputs out, its gate meets the activation criterion. -/
theorem Piece.Packed.ready {P : Piece S} (hp : P.Packed e) (v : e.Valid) (hf : Fits e S)
    {tol : ℝ} (ht : e.s ≤ tol)
    (hw : Up (tol/2) (S.weight Set.univ) (S.weight P.xs)) :
    Ready e S tol P.table where
  gate := hp.good.gate
  nonneg z x y := by unfold table; split <;> decide
  activates := by
    obtain ⟨M,rfl⟩ := hp
    intro U _ h N hh hn hc
    exact ⟨M.cert h, M.cert_valid h v hf hh hn hc, M.claim h v hf hh ht hw⟩

end OAI.NumberTheory.EllipticRank.Housing
