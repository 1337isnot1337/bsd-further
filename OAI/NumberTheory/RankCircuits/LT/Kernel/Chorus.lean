/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open scoped InnerProductSpace

variable
  {E H J : Type}
  [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Module Module.End

/-- Orthonormal joint eigenfamily lifting through L and seeing P fully. -/
structure Chorus (L : E →ₗ[ℂ] H) (B : J → End ℂ E) (S : Set J) (P : H →L[ℂ] H) where
  I : Type
  v : I → E
  orth : Orthonormal ℂ (fun i => L (v i))
  sing (i) (j : J) (h : j ∈ S) : ∃ c : ℂ, B j (v i) = c • v i
  live (i) : P (L (v i)) ≠ 0
  full (x : H) (h : ∀ i, ⟪L (v i), x⟫_ℂ = 0) : P x = 0

open Submodule Complex in
/-- Build a chorus when the compact symmetric operator P sends H into
the lift, and on the lift comes from one of our commuting operators. -/
lemma chorus {L : E →ₗ[ℂ] H} (inj : Function.Injective L)
    {P : H →L[ℂ] H} (compact : IsCompactOperator P) (symm : P.IsSymmetric)
    (rg : ∀ y, ∃ x, L x = P y)
    {B : J → End ℂ E} {S : Set J}
    (comm : ∀ i ∈ S, ∀ j ∈ S, ∀ x, B i (B j x) = B j (B i x))
    (adj : ∀ i ∈ S, ∃ j ∈ S, ∀ x y,
      ⟪L x, L (B i y)⟫_ℂ = ⟪L (B j x), L y⟫_ℂ)
    {p : J} (pm : p ∈ S) (pull : ∀ x, P (L x) = L (B p x)) :
    Nonempty (Chorus L B S P) := by
  have decomp (μ : {μ : ℂ // μ ≠ 0}) :
      ∃ (ι : Type) (v : ι → E), Orthonormal ℂ (fun i => L (v i)) ∧
        (∀ i, P (L (v i)) = μ.1 • L (v i)) ∧
        (∀ i j, j ∈ S → ∃ c : ℂ, B j (v i) = c • v i) ∧
        ∀ y, (∀ i, ⟪L (v i), y⟫_ℂ = 0) → ∀ z ∈ eigenspace P.toLinearMap μ.1, ⟪z, y⟫_ℂ = 0 := by
    let R := eigenspace P.toLinearMap μ.1
    have : FiniteDimensional ℂ R := ContinuousLinearMap.finite_dimensional_eigenspace compact μ.1 μ.2
    have hR : R ≤ LinearMap.range L := by
      intro y hy
      have h := rg (μ.1⁻¹ • y)
      rwa [map_smul, show P y = μ.1 • y from mem_eigenspace_iff.mp hy,
        smul_smul, inv_mul_cancel₀ μ.2, one_smul] at h
    let e := comap_equiv_self_of_inj_of_le inj hR
    have eL (z : R) : L (e.symm z).1 = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
    have st (i : S) : ∀ x ∈ R.comap L, B i.1 x ∈ R.comap L := fun x hx => by
      have hp : B p x = μ.1 • x := inj (by rw [← pull, map_smul]; exact mem_eigenspace_iff.mp hx)
      exact mem_eigenspace_iff.mpr (show P (L (B i.1 x)) = μ.1 • L (B i.1 x) by
        rw [pull, comm p pm i.1 i.2, hp, map_smul, map_smul])
    let f (i : S) : End ℂ R := e.toLinearMap ∘ₗ (B i.1).restrict (st i) ∘ₗ e.symm.toLinearMap
    have fc (a b : S) : Commute (f a) (f b) := by
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      exact Subtype.ext (congrArg L (comm a.1 a.2 b.1 b.2 (e.symm x).1))
    have closed (i : S) : ∃ j, star (f i) = f j := by
      obtain ⟨j, hj, ha⟩ := adj i.1 i.2
      refine ⟨⟨j, hj⟩, ((LinearMap.eq_adjoint_iff _ _).mpr ?_).symm⟩
      intro u v
      change ⟪L (B j (e.symm u).1), v.1⟫_ℂ = ⟪u.1, L (B i.1 (e.symm v).1)⟫_ℂ
      rw [← eL u, ← eL v]
      exact (ha _ _).symm
    -- The real and imaginary parts are self-adjoint and commute with one another.
    let parts : S ⊕ S → selfAdjoint (End ℂ R) :=
      Sum.elim (fun i => realPart (f i)) (fun i => imaginaryPart (f i))
    let T (k : S ⊕ S) : End ℂ R := parts k
    have Ts k : (T k).IsSymmetric :=
      (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr (parts k).property
    have commute_parts (g : End ℂ R) (h : ∀ i, Commute g (f i)) (k) : Commute g (T k) := by
      have hs i : Commute g (star (f i)) := by
        obtain ⟨j, hj⟩ := closed i
        rw [hj]
        exact h j
      cases k with
      | inl i =>
        simp only [T, parts, Sum.elim_inl, realPart_apply_coe]
        exact ((h i).add_right (hs i)).smul_right _
      | inr i =>
        simp only [T, parts, Sum.elim_inr, imaginaryPart_apply_coe]
        exact (((h i).sub_right (hs i)).smul_right _).smul_right _
    have Tc : Pairwise (Function.onFun Commute T) := fun k l _ =>
      commute_parts (T k) (fun i => (commute_parts (f i) (fc i) k).symm) l
    classical
    -- Collect the orthonormal bases of the joint eigenspaces into a basis of R.
    let Q (χ : S ⊕ S → ℂ) := ⨅ k, eigenspace (T k) (χ k)
    let b χ := (stdOrthonormalBasis ℂ (Q χ)).toBasis
    have dec : DirectSum.IsInternal Q :=
      LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute Ts Tc
    let w := dec.collectedBasis b
    have wo : Orthonormal ℂ w := dec.collectedBasis_orthonormal
      (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces Ts) (fun χ => by simp [b])
    refine ⟨_, fun i => (e.symm (w i)).1, ?_,
      fun i => by dsimp only; rw [eL]; exact mem_eigenspace_iff.mp (w i).2, ?_, ?_⟩
    · simp only [eL]
      exact wo.comp_linearIsometry R.subtypeₗᵢ
    · rintro ⟨χ, a⟩ j hj
      let i : S := ⟨j, hj⟩
      let z := w ⟨χ, a⟩
      have he k : T k z = χ k • z :=
        mem_eigenspace_iff.mp ((mem_iInf _).mp (dec.collectedBasis_mem b ⟨χ, a⟩) k)
      -- Recombine the two parts on their common eigenvector.
      refine ⟨χ (.inl i) + I * χ (.inr i), inj ?_⟩
      dsimp only
      rw [map_smul, eL]
      suffices f i z = (χ (.inl i) + I * χ (.inr i)) • z from congrArg Subtype.val this
      have split : T (.inl i) + I • T (.inr i) = f i :=
        realPart_add_I_smul_imaginaryPart (f i)
      rw [← split, LinearMap.add_apply, LinearMap.smul_apply, he, he, smul_smul, add_smul]
    · intro y hy z hz
      simp only [eL] at hy
      have vanish : (innerSL ℂ y).toLinearMap.comp R.subtype = 0 :=
        w.ext fun i => inner_eq_zero_symm.mp (hy i)
      exact inner_eq_zero_symm.mp (LinearMap.congr_fun vanish ⟨z, hz⟩)
  choose ι v orth ev sing full using decomp
  have joint := symm.orthogonalFamily_eigenspaces.comp
    (Subtype.val_injective (p := fun μ : ℂ => μ ≠ 0))
  refine ⟨Σ μ : {μ : ℂ // μ ≠ 0}, ι μ, fun i => v i.1 i.2,
    joint.orthonormal_sigma_orthonormal (fun μ =>
      (orth μ).codRestrict _ (fun i => mem_eigenspace_iff.mpr (ev μ i))),
    fun i => sing i.1 i.2, fun i => by
      rw [ev i.1 i.2]
      exact smul_ne_zero i.1.2 ((orth i.1).ne_zero i.2),
    fun y hy => ?_⟩
  · have hpy : P y ∈ (⨆ μ, eigenspace P.toLinearMap μ)ᗮ := by
      rw [← iInf_orthogonal, mem_iInf]; intro μ z hz
      rw [show ⟪z, P y⟫_ℂ = ⟪P z, y⟫_ℂ from (symm z y).symm,
        show P z = μ • z from mem_eigenspace_iff.mp hz, inner_smul_left]
      by_cases hμ : μ = 0
      · simp [hμ]
      · exact mul_eq_zero_of_right _ (full ⟨μ, hμ⟩ y (fun a => hy ⟨⟨μ, hμ⟩, a⟩) z hz)
    rwa [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot compact symm,
      mem_bot] at hpy

open Filter Topology

/-- Parseval when y pairs to zero against the perpendicular. -/
lemma listen_sum {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (h : ∀ z, (∀ i, ⟪v i,z⟫_ℂ = 0) → ⟪y,z⟫_ℂ = 0) :
    HasSum (fun i => ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ) ⟪x,y⟫_ℂ := by
  let a i := ⟪v i,x⟫_ℂ
  obtain ⟨w,sum⟩ : Summable (fun i => a i • v i) :=
    (hv.orthogonalFamily.summable_iff_norm_sq_summable a).mpr
      (hv.inner_products_summable x)
  have hw : ⟪x,y⟫_ℂ = ⟪w,y⟫_ℂ := by
    rw [← sub_eq_zero, ← inner_sub_left]
    refine inner_eq_zero_symm.mp (h (x-w) (fun i => ?_))
    rw [inner_sub_right, sub_eq_zero]
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (tendsto_const_nhds.inner (𝕜 := ℂ) sum)
    filter_upwards [eventually_finset_mem_atTop i] with s hs
    exact (hv.inner_right_sum a hs).symm
  rw [hw]
  simpa only [innerSL_apply_apply, inner_smul_right, ← starRingEnd_apply, map_mul, a, inner_conj_symm]
    using (sum.mapL (innerSL ℂ y)).star

omit [CompleteSpace H] in
lemma listen_bound {v : J → H} (hv : Orthonormal ℂ v) (x y : H)
    (s : Finset J) :
    ‖∑ i ∈ s, ⟪x,v i⟫_ℂ * ⟪v i,y⟫_ℂ‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  calc
    _ ≤ ∑ i ∈ s, (‖⟪v i,x⟫_ℂ‖^2 + ‖⟪v i,y⟫_ℂ‖^2) := by
      refine norm_sum_le_of_le _ (fun i _ => ?_)
      rw [norm_mul, norm_inner_symm]
      nlinarith [sq_nonneg (‖⟪v i,x⟫_ℂ‖ - ‖⟪v i,y⟫_ℂ‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hv.sum_inner_products_le x) (hv.sum_inner_products_le y)

omit [CompleteSpace H] in
lemma listen_countable {v : J → H} (hv : Orthonormal ℂ v)
    {X : Type} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    {f : X → H} (c : Continuous f) (detect : ∀ i, ¬ ∀ x, ⟪f x, v i⟫_ℂ = 0) :
    Countable J := by
  obtain ⟨s,cs,dense⟩ := TopologicalSpace.exists_countable_dense X
  let g i x := ‖⟪v i, f x⟫_ℂ‖^2
  have cover := cs.biUnion (t := fun x _ => Function.support (fun i => g i x))
    (fun x _ => (hv.inner_products_summable (f x)).countable_support)
  refine Set.countable_univ_iff.mp (cover.mono fun i _ => ?_)
  obtain ⟨x, hx⟩ := not_forall.mp (detect i)
  obtain ⟨z, hz, ne⟩ := dense.exists_mem_open (U := {z | ⟪f z, v i⟫_ℂ ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) ⟨x, hx⟩
  exact Set.mem_iUnion₂.mpr ⟨z, hz, pow_ne_zero 2
    (norm_ne_zero_iff.mpr (mt inner_eq_zero_symm.mp ne))⟩

end OAI.NumberTheory.RankCircuits.LT.Kernel
