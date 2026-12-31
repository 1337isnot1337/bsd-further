/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Coordinates
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Dual

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

open Length
open scoped TensorProduct

variable {p : Nat.Primes} {D : Type} [AddCommGroup D] {a : ℝ} {k : ℕ}

namespace Cyclic

variable (c : Cyclic p D)

include c in
/-- The row reads the given linear map at its original precision and depth. -/
lemma lift_row_exact (f : Amb p D →ₗ[Ainf p] Cell p k a) :
    ∃ r : Row p D, ∃ e : r.k = k, (e ▸ r.readLin a : Amb p D →ₗ[Ainf p] Cell p k a) = f := by
  have killed (i : Fin c.d) : (p.val : Ainf p) ^ c.k i • f (c.gen i) = 0 := by
    rw [← map_smul, kill_gen, map_zero]
  choose s hs using fun i => cell_torsion_iff.mp (killed i)
  let t (i : Fin c.d) := (p.val : Ainf p) ^ (k - c.k i) * s i
  let r : Row p D :=
    { k := k
      val := fun x => ∑ i, (c.row i).val x * t i
      add := by
        intro x y
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum (fun i _ => ?_)
        have hk : k ≤ c.k i + (k - c.k i) := by omega
        rw [← add_mul, ← sub_mul]
        apply dvd_trans (pow_dvd_pow (p.val : Ainf p) hk)
        rw [pow_add]
        exact mul_dvd_mul ((c.row i).add x y) (dvd_mul_right _ _) }

  have hval (x : D) : cell p k a (r.val x) = f ((1 : Ainf p) ⊗ₜ[ℤ] x) := by
    change cell p k a (∑ i, (c.row i).val x * t i) = _
    rw [map_sum, ← c.sum_gen, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [cell_mul, map_smul, ← hs]
  refine ⟨r, rfl, ?_⟩
  change r.readLin a = f
  apply LinearMap.ext
  intro z
  obtain ⟨ι, inst, w, x, rfl⟩ := amb_sum z
  rw [r.read_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell_mul, hval, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Lift a rectangle-valued form to a row of the same precision. -/
lemma lift_row (ha : Attain p a) (hk : ∀ i, c.k i ≤ k)
    (f : Amb p D →ₗ[Ainf p] Cell p k a) :
    ∃ r : Row p D, r.k = k ∧ r.ker a = LinearMap.ker f := by
  -- The exact lift no longer requires attainment.
  let _ := ha
  obtain ⟨r, e, he⟩ := c.lift_row_exact f
  subst k
  exact ⟨r, rfl, congrArg LinearMap.ker he⟩

lemma equations (hk : ∀ i, c.k i ≤ k + 1)
    (L : Lat p D) (hL : Tight L ⊤)
    (ha : Attain p a) (hb : shift ⊤ a ≤ L) :
    ∃ rs : List (Row p D), (∀ r ∈ rs, r.k = k + 1) ∧ (Rows.uniform rs a).ker = L := by
  have bd : BoundCell L k a :=
    { attain := ha
      depth := fun _ => hb (smul_mem_shift trivial)
      digit := fun x => by rw [c.kill_amb hk x]; exact L.zero_mem }
  obtain ⟨fs,hfs⟩ := bd.equations hL
  choose r hr he using c.lift_row ha hk
  refine ⟨fs.map r, ?_, ?_⟩
  · intro s hs
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hs
    exact hr f
  · ext z
    rw [Rows.mem_uniform]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, he,
      LinearMap.mem_ker]
    exact hfs z

end Cyclic

lemma equations [Finite D] (hD : Primary p D)
    (L : Lat p D) (hL : Tight L ⊤)
    (ha : Attain p a) (hb : shift ⊤ a ≤ L) :
    ∃ rs : List (Row p D), (Rows.uniform rs a).ker = L := by
  obtain ⟨c⟩ := hD.exists_cyclic
  have hk : ∀ i, c.k i ≤ Finset.univ.sup c.k + 1 :=
    fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
  obtain ⟨rs,_,h⟩ := c.equations hk L hL ha hb
  exact ⟨rs,h⟩

end OAI.NumberTheory.BSD.RADCOM.Witt
