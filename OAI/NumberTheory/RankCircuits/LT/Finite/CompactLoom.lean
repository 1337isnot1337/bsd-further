/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.UniformSpace.HeineCantor

public import OAI.NumberTheory.RankCircuits.LT.Finite.Shuttle
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto

namespace Threader

-- A finite list of translates whose sum is constant computes the Haar average.
private theorem sample {G J : Type*} [Group G] [Fintype J] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Amp G) (mass : A.mass = 1) (inv : ∀ x, Amp.point x * A = A)
    (lift : J → G) {f : G → ℂ} (hf : Continuous f)
    (h : ∀ x, ∑ i, f (lift i * x) = ∑ i, f (lift i)) :
    (Fintype.card J : ℂ) * A f = ∑ i, f (lift i) := by
  have z := congrArg (fun g => A g) (funext h)
  rw [Amp.eval_const, mass, Amp.eval_sum] at z
  · simpa only [← Amp.point_mul_apply _ A hf, inv, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_mul] using z
  · intro i hi; fun_prop

section
variable {R S : Type*} [CommRing R] [CommRing S] (s : R →+* R) (t : S →+* S) (q : R →+* S)

-- Lift each matrix, fixed if it was fixed.
private theorem able
    {d : ℕ} (hc : ∀ x, s^[d] x = x)
    (link : Function.Semiconj q s t) (onto : Function.Surjective q) (unit : IsUnit (d : R))
    (lift_unit : ∀ x, IsUnit (q x) → IsUnit x) (X : GL2 S)
    : ∃ Y : GL2 R, GL2.map q Y = X ∧ (GL2.map t X = X → GL2.map s Y = Y) := by
  have take (y : S) : ∃ x, q x = y ∧ (t y = y → s x = x) := by
    obtain ⟨x, hx⟩ := onto y
    by_cases h : t y = y
    · let z := ∑ i ∈ Finset.range d, s^[i] x
      let w := (unit.unit⁻¹ : Rˣ) * z
      have dw : d * w = z := Units.mul_inv_cancel_left unit.unit z
      refine ⟨w, (unit.map q).mul_left_cancel ?_, fun _ => unit.mul_left_cancel ?_⟩
      · rw [← map_mul, dw]
        unfold z
        simp only [map_sum, fun i => link.iterate_right i x, hx, Function.iterate_fixed h,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_natCast]
      · rw [dw, ← map_natCast s, ← map_mul, dw]
        apply add_right_cancel (b := x)
        conv_rhs => rhs; rw [← hc x]
        unfold z
        rw [← Finset.sum_range_succ (fun i => s^[i] x), Finset.sum_range_succ']
        simp only [map_sum, Function.iterate_succ_apply', Function.iterate_zero_apply]
    · exact ⟨x, hx, fun e => (h e).elim⟩
  choose a qx fix using take
  refine ⟨⟨a X.a, a X.b, a X.c, a X.d, lift_unit _ ?_⟩, ?_, ?_⟩
  · simpa only [map_sub, map_mul, qx] using X.unit
  · exact GL2.ext (qx _) (qx _) (qx _) (qx _)
  · intro h
    exact GL2.ext (fix _ (congrArg GL2.a h)) (fix _ (congrArg GL2.b h)) (fix _ (congrArg GL2.c h))
      (fix _ (congrArg GL2.d h))

private theorem finite_stage
    [TopologicalSpace R] [IsTopologicalRing R] [Finite S]
    {d : ℕ} (dpos : 0 < d) (hc : ∀ x, s^[d] x = x)
    (cs : Continuous s) (link : Function.Semiconj q s t) (onto : Function.Surjective q)
    (unit : IsUnit (d : R)) (lift_unit : ∀ x, IsUnit (q x) → IsUnit x)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s))) (ma : A.mass = 1)
    (ia : ∀ x, Amp.point x * A = A) (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B)
    {f : R × R → ℂ} (hf : Continuous f) (fin : ∀ x y, Prod.map q q x = Prod.map q q y → f x = f y)
    : B (fun x => f (traceDet x.1)) = A (fun x => f (traceDet (bfold (GL2.map s) d x))) := by
  let J := spool (GL2.map t) × GL2 S
  let : Fintype J := Fintype.ofFinite _
  choose lift lifted fixed using able s t q hc link onto unit lift_unit
  let a (j : J) := lift j.2
  let b (j : J) : spool (GL2.map s) := ⟨lift j.1, fixed _ j.1.2⟩

  have per : ∀ x, t^[d] x = x :=
    onto.forall.mpr fun x => by rw [← link.iterate_right d, hc]
  have sep' : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - t^[i] a) := by
    intro i hi
    obtain ⟨x, h⟩ := sep i hi
    exact ⟨q x, by rw [← link.iterate_right i, ← map_sub]; exact h.map q⟩
  have locality' : ∀ x y : S, IsUnit (x + y) → IsUnit x ∨ IsUnit y := by
    refine onto.forall₂.mpr fun x y => ?_
    rw [← map_add]
    exact fun h => (locality x y (lift_unit _ h)).imp (·.map q) (·.map q)
  obtain ⟨π, hπ⟩ := loom t dpos per locality' sep'

  -- Right translation in either group permutes one coordinate of J.
  have cfa : Continuous (fun x => f (traceDet (bfold (GL2.map s) d x))) := by fun_prop
  have cfb : Continuous (fun x : spool (GL2.map s) => f (traceDet x.val)) := by fun_prop
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := J)))
  rw [sample A ma ia a cfa, sample B mb ib b cfb]
  · refine Fintype.sum_equiv π _ _ fun i => fin _ _ ?_
    unfold a b
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link]
    simp only [lifted]
    exact (hπ i).symm
  · intro x
    have fix : GL2.map t (GL2.map q x.val) = GL2.map q x.val := by
      rw [← show GL2.map q (GL2.map s x.val) = GL2.map t (GL2.map q x.val) by
        ext <;> exact link _, show GL2.map s x.val = x.val from x.property]
    let k : J := (⟨_, fix⟩, 1)
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun i => fin _ _ ?_
    change Prod.map q q (traceDet (lift i.1 * x.val)) =
      Prod.map q q (traceDet (lift (i * k).1))
    rw [← traceDet_map, ← traceDet_map, map_mul, lifted, lifted]
    rfl
  · intro x
    refine Fintype.sum_equiv (Equiv.mulRight ((1, GL2.map q x) : J)) _ _ fun i => fin _ _ ?_
    unfold a
    rw [← traceDet_map, ← traceDet_map, glmap_bfold _ q link, glmap_bfold _ q link,
      map_mul, lifted, lifted]
    rfl

end

-- It suffices to match continuous tests up to arbitrarily small uniform errors.
open Filter Topology in
private theorem amp_approx {X : Type*} [TopologicalSpace X] (A B : Amp X)
    (h : ∀ f : X → ℂ, Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ g, Continuous g ∧ (∀ x, dist (f x) (g x) ≤ ε) ∧ A g = B g) : A = B := by
  obtain ⟨C, _, _, H⟩ := (A - B).bounded
  refine Amp.ext fun f hf => ?_
  rw [← sub_eq_zero, ← Amp.sub_apply]
  have b (ε : ℝ) (hε : 0 < ε) : dist ((A - B) f) 0 ≤ C * ε := by
    obtain ⟨g, hg, close, eq⟩ := h f hf ε hε
    simpa only [Amp.sub_apply, eq, sub_self] using H.dist hf hg hε.le (fun x _ => close x)
  have t : Tendsto (fun ε => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall b)

/-- The integral-unit compact matching. -/
theorem compact_loom
    {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompactSpace R]
    (ball : ∀ x : R, ‖x‖ ≤ 1) (locality : ∀ x : R, IsUnit x ↔ ‖x‖ = 1)
    (s : R →+* R) (isom : Isometry s)
    {d : ℕ} (dpos : 0 < d) (hc : ∀ x, s^[d] x = x) (unit : IsUnit (d : R))
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ a, IsUnit (a - s^[i] a))
    (A : Amp (GL2 R)) (B : Amp (spool (GL2.map s))) (ma : A.mass = 1)
    (ia : ∀ x, Amp.point x * A = A) (mb : B.mass = 1) (ib : ∀ x, Amp.point x * B = B)
    : B.push (fun x => traceDet x.1) = A.push (fun x => traceDet (bfold (GL2.map s) d x)) := by
  have cs := isom.continuous
  refine amp_approx _ _ fun f hf ε hε => ?_
  obtain ⟨r, hr, close⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε

  -- The small ball ideal gives a finite quotient with uniformly small fibers.
  let r' := min 1 r
  have r'pos : 0 < r' := lt_min one_pos hr
  let I : Ideal R := {
    carrier := {x | ‖x‖ < r'}
    add_mem' := fun {x y} xh yh => (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt xh yh)
    zero_mem' := by simpa
    smul_mem' := fun a x xh =>
      (norm_mul_le a x).trans_lt ((mul_le_of_le_one_left (norm_nonneg x) (ball a)).trans_lt xh)
  }
  let q := Ideal.Quotient.mk I
  let t : R ⧸ I →+* R ⧸ I :=
    Ideal.Quotient.lift I (q.comp s) (by
      intro x xh
      change q (s x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖s x‖ < _
      simpa only [isom.norm_map_of_map_zero (map_zero s)] using (show ‖x‖ < r' from xh))
  have : Finite (R ⧸ I) :=
    AddSubgroup.quotient_finite_of_isOpen I.toAddSubgroup
      (isOpen_lt continuous_norm continuous_const)
  have link : Function.Semiconj q s t := fun x => by rfl

  have loc (x y : R) : IsUnit (x + y) → IsUnit x ∨ IsUnit y := by
    simp only [locality]
    intro h
    rcases le_max_iff.mp (h ▸ IsUltrametricDist.norm_add_le_max x y) with l | l
    · exact .inl ((ball x).antisymm l)
    · exact .inr ((ball y).antisymm l)

  -- Choosing any representative in each fiber approximates the original test.
  let Q := Prod.map q q
  have fiber (x y) : Q x = Q y ↔ dist x y < r' := by
    rw [Prod.ext_iff, Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
    exact and_congr (Ideal.Quotient.eq (I := I)) (Ideal.Quotient.eq (I := I))
  have rep (x) : Q (Function.invFun Q (Q x)) = Q x := Function.invFun_eq ⟨x, rfl⟩
  let g := f ∘ Function.invFun Q ∘ Q
  have cg : Continuous g :=
    Metric.continuous_iff.mpr fun x _ h =>
      ⟨r', r'pos, fun y hy => by simp [g, (fiber y x).mpr hy, h]⟩
  refine ⟨g, cg, fun x => (close ?_).le, ?_⟩
  · exact ((fiber _ _).mp (rep x).symm).trans_le (min_le_right ..)
  rw [Amp.push_apply _ (by fun_prop) cg, Amp.push_apply _ (by fun_prop) cg]
  refine finite_stage s t q dpos hc cs link Ideal.Quotient.mk_surjective unit ?_ loc sep A B ma ia
    mb ib cg (fun _ _ he => congrArg (f ∘ Function.invFun Q) he)
  · intro x hx
    obtain ⟨y', hy⟩ := hx.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
    have small : ‖1 - x*y‖ < r' :=
      Ideal.Quotient.eq.mp (show q 1 = q (x * y) by rw [map_mul, map_one]; exact hy.symm)
    rcases loc (x * y) (1 - x * y) (by simp) with h | h
    · exact (IsUnit.mul_iff.mp h).1
    · exact ((lt_min_iff.mp small).1.ne ((locality _).mp h)).elim

end Threader

end OAI.NumberTheory.RankCircuits.LT
