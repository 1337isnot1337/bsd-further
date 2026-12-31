/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Logic.Function.Const

public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.congr (h : L.Pure T) (e : ∀ x, T x = T' x) : L.Pure T' := funext e ▸ h

theorem pure_const (L : Layout S X) (c : K) : L.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ _ _ _ => rfl, by simp⟩

theorem At.pure {s : S} (h : L.At s T) : L.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h x y e
  · rfl

/-- A pure tensor factors over a finite subset of the layout support.
The same scalar and local factors work on every finite superset of that subset. -/
theorem Pure.factor_on_supersets (h : L.Pure T) :
    ∃ s : Finset S, ↑s ⊆ L.supp ∧
      ∃ (c : K) (f : S → X → K), (∀ i, L.At i (f i)) ∧
        ∀ t : Finset S, s ⊆ t → ∀ x, T x = c * ∏ i ∈ t, f i x := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  -- Factors outside the support are constant. Absorb their product into the scalar.
  have outside : Function.IsConst (fun x => ∏ i ∈ s with i ∉ L.supp, f i x) := by
    intro x y
    apply Finset.prod_congr rfl
    intro i hi
    exact hf i x y (L.rel_of_notMem (Finset.mem_filter.mp hi).2 x y)
  obtain ⟨d, hd⟩ := Function.isConst_iff_exists_forall_eq.mp outside
  let u := s.filter (· ∈ L.supp)
  refine ⟨u, fun _ hi => (Finset.mem_filter.mp hi).2, c * d,
    fun i x => if i ∈ u then f i x else 1, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i x y e]
  · intro t hut x
    dsimp only
    rw [he x, ← Finset.prod_filter_not_mul_prod_filter s (· ∈ L.supp), hd x, ← mul_assoc,
      Finset.prod_ite_mem, Finset.inter_eq_right.mpr hut]

theorem Pure.mul (h : L.Pure T) (k : L.Pure T') : L.Pure (fun x => T x * T' x) := by
  classical
  obtain ⟨s, -, c, f, hf, he⟩ := h.factor_on_supersets
  obtain ⟨t, -, d, g, hg, he'⟩ := k.factor_on_supersets
  refine ⟨s ∪ t, c * d, fun i x => f i x * g i x, ?_, ?_⟩
  · intro i x y e
    exact congrArg₂ (· * ·) (hf i x y e) (hg i x y e)
  · intro x
    dsimp only
    rw [he (s ∪ t) Finset.subset_union_left, he' (s ∪ t) Finset.subset_union_right,
      mul_mul_mul_comm, Finset.prod_mul_distrib]

theorem pure_prod {J : Type*} {s : Finset J} {T : J → X → K} (h : ∀ i ∈ s, L.Pure (T i))
    : L.Pure (fun x => ∏ i ∈ s, T i x) := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => .mul) (L.pure_const 1) h

theorem Pure.pull {f : Y → X} (h : L.Pure T) (hf : M.Local L f) : M.Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).pull hf, fun y => e (f y)⟩

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) : (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem Pure.map (h : L.Pure T) (f : S → S') : (L.map f).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map f).pure)

theorem Pure.hom
    [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K'] (h : L.Pure T) (f : F)
    : L.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨
    s,
    f c,
    fun i x => f (g i x),
    fun i => (hg i).then_apply f,
    fun x => by simp only [e, map_mul, _root_.map_prod]
  ⟩

/-- Factor over any finite site set containing the support. -/
theorem Pure.factor (h : L.Pure T) (s : Finset S) (hs : L.supp ⊆ s)
    : ∃ (c : K) (f : S → X → K), (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x := by
  obtain ⟨t, ht, c, f, hf, e⟩ := h.factor_on_supersets
  exact ⟨c, f, hf, e s (Finset.coe_subset.mp (ht.trans hs))⟩

theorem Pure.factor_nonempty (h : L.Pure T) (s : Finset S) (hne : s.Nonempty) (hs : L.supp ⊆ s)
    : ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i ∈ s, f i x := by
  classical
  obtain ⟨c, f, hf, e⟩ := h.factor s hs
  obtain ⟨a, ha⟩ := hne
  refine ⟨fun i x => (if i = a then c else 1) * f i x, ?_, ?_⟩
  · intro i x y he
    dsimp only
    rw [hf i x y he]
  · intro x
    simp only [e, Finset.prod_mul_distrib]
    simp [ha]

theorem Pure.factor_all [Fintype S] [Nonempty S] (h : L.Pure T)
    : ∃ f : S → X → K, (∀ i, L.At i (f i)) ∧ ∀ x, T x = ∏ i, f i x :=
  h.factor_nonempty _ Finset.univ_nonempty (by simp)

end Monoid

/-- Equality tests between indices computed locally are themselves pure. -/
theorem pure_eq
    [CommMonoidWithZero K] [Finite Y] [DecidableEq Y]
    {f g : X → Y} (hf : L.Local M f) (hg : L.Local M g)
    : L.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := M.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if M.coord i (f x) = M.coord i (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [(M.coord_eq_iff i ..).mpr (hf i e), (M.coord_eq_iff i ..).mpr (hg i e)]
  · intro x
    have he : (∀ i ∈ s, M.coord i (f x) = M.coord i (g x)) ↔ f x = g x :=
      M.coord_eq_on_iff (B := s) (by simp [s]) (f x) (g x)
    simp only [one_mul, Finset.prod_boole, he]

variable [CommSemiring K]

/-- Sum over a finite tensor index factors into sums over leg indices. -/
theorem sum_factor
    [Fintype X] [Nonempty X]
    (s : Finset S) (hs : L.supp ⊆ s)
    (f : S → X → K) (hf : ∀ i, L.At i (f i))
    : ∑ x, ∏ i ∈ s, f i x = ∏ i ∈ s, ∑ᶠ y : L.Leg i, f i y.out := by
  classical
  let (i : S) := Fintype.ofFinite (L.Leg i)
  simp only [finsum_eq_sum_of_fintype, ← Finset.prod_coe_sort s, Fintype.prod_sum]
  apply Fintype.sum_equiv (L.legEquivOn s hs)
  intro x
  apply Finset.prod_congr rfl
  intro i _
  exact hf i _ _ ((L.coord_eq_iff i ..).mp (L.coord_out i _).symm)

/-- Pure tensors remain pure when we sum out an index. -/
theorem Pure.contract [Fintype Y] {T : X × Y → K} (h : (L.prod M).Pure T)
    : L.Pure (fun x => ∑ y, T (x,y)) := by
  classical
  rcases isEmpty_or_nonempty Y with hem | hn
  · simpa using L.pure_const (0 : K)
  obtain ⟨s, -, c, f, hf, e⟩ := h.factor_on_supersets
  let t := s ∪ M.finite_supp.toFinset
  have ht : M.supp ⊆ t := by simp [t]
  refine ⟨t, c, fun i x => ∑ᶠ z : M.Leg i, f i (x, z.out), ?_, ?_⟩
  · intro i x x' he
    apply finsum_congr
    intro z
    exact hf i _ _ ⟨he, M.refl ..⟩
  · intro x
    have hy (i : S) : M.At i (fun y => f i (x, y)) :=
      fun y y' he => hf i (x, y) (x, y') ⟨L.refl .., he⟩
    simp_rw [e t Finset.subset_union_left]
    rw [← Finset.mul_sum, M.sum_factor t ht (fun i y => f i (x, y)) hy]

/-! ## Restriction calculus -/

theorem res_kernel [Fintype X] (T : X → K) {f : X × Y → K} (hf : (L.prod M).Pure f)
    : L.Res T M (fun y => ∑ x, T x * f (x,y)) :=
  (L.res_iff M ..).mpr ⟨f, hf, fun _ => rfl⟩

theorem res_pull_mul
    [Finite X] (T : X → K) {f : Y → X} {g : Y → K} (hf : M.Local L f) (hg : M.Pure g)
    : L.Res T M (fun y => T (f y) * g y) := by
  classical
  let := Fintype.ofFinite X
  -- The equality test selects the single input f y.
  have he := pure_eq (K := K) (L.local_fst M) (hf.comp (L.local_snd M))
  simpa using res_kernel T ((hg.pull (L.local_snd M)).mul he)

theorem res_pull [Finite X] (T : X → K) {f : Y → X} (hf : M.Local L f)
    : L.Res T M (fun y => T (f y)) := by
  simpa using res_pull_mul T hf (M.pure_const (1 : K))

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) : L.Res T L T := res_pull T L.local_id

theorem res_mul [Finite X] (T : X → K) (h : L.Pure T') : L.Res T L (fun x => T x * T' x) :=
  res_pull_mul T L.local_id h

/-- After a restriction, pull back its output locally, multiply by a pure tensor
and sum over the last index. Only the input and the summed index need to be finite. -/
theorem Res.pull_contract [Finite X] [Fintype I] {D : Layout S I}
    (h : L.Res T M U) {f : Z × I → Y} {g : Z × I → K}
    (hf : (N.prod D).Local M f) (hg : (N.prod D).Pure g) :
    L.Res T N (fun z => ∑ i, U (f (z, i)) * g (z, i)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨k, hk, e⟩ := h
  -- At fixed input x and output z, contract k (x, f (z, i)) * g (z, i) over i.
  have hx : ((L.prod N).prod D).Local L (fun p => p.1.1) := fun _ _ _ h => h.1.1
  have hzi : ((L.prod N).prod D).Local (N.prod D) (fun p => (p.1.2, p.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2⟩
  have hkernel := hk.pull (hx.prod (hf.comp hzi))
  refine ⟨_, (hkernel.mul (hg.pull hzi)).contract, ?_⟩
  intro z
  simp only [e, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Summing out a finite output index preserves a restriction. -/
theorem Res.contract [Finite X] [Fintype Z] {W : Y × Z → K}
    (h : L.Res T (M.prod N) W) : L.Res T M (fun y => ∑ z, W (y, z)) := by
  simpa only [id_eq, mul_one] using
    h.pull_contract (N := M) (D := N) (M.prod N).local_id ((M.prod N).pure_const (1 : K))

/--
Pull back along a local map, multiply by a pure tensor and sum out
an index.
-/
theorem res_pull_contract
    [Finite X] [Fintype Z]
    (T : X → K)
    {f : Y × Z → X} {g : Y × Z → K} (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    : L.Res T M (fun y => ∑ z, T (f (y,z)) * g (y,z)) :=
  (L.res_refl T).pull_contract hf hg

theorem Res.trans [Finite X] [Finite Y] (h : L.Res T M U) (k : M.Res U N V) : L.Res T N V := by
  let := Fintype.ofFinite Y
  obtain ⟨g, hg, e⟩ := (M.res_iff N U V).mp k
  rw [funext e]
  have swap := (N.local_snd M).prod (N.local_fst M)
  exact h.pull_contract (N.local_snd M) (hg.pull swap)

theorem Res.map (h : L.Res T M U) (f : S → S') : (L.map f).Res T (M.map f) U := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g, by rw [← map_prod]; exact hg.map f, e⟩

theorem Res.hom
    [Finite X] [CommSemiring K']
    {F : Type*} [FunLike F K K'] [RingHomClass F K K']
    (h : L.Res T M U) (f : F)
    : L.Res (fun x => f (T x)) M (fun y => f (U y)) := by
  let := Fintype.ofFinite X
  rw [res_iff] at h ⊢
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.hom f, fun y => by simp only [e, map_sum, map_mul]⟩

theorem Res.tmul
    [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U')
    : (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := h'
  -- Pair each input with its own output before applying the tensor product of kernels.
  have regroup : ((L.prod L').prod (M.prod M')).Local ((L.prod M).prod (L'.prod M'))
      (Equiv.prodProdProdComm X X' Y Y') :=
    fun _ _ _ h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  refine ⟨_, (hf.tmul hg).pull regroup, ?_⟩
  intro y
  rw [tmul_apply, e, e', Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)] (g : (I → X) → K)
    : ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  symm
  apply Fintype.sum_of_injective (Function.const I) Function.const_injective
  · intro x hx
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : ¬ ∀ j k, x j = x k := fun he => hx ⟨x i, funext (he i)⟩
    simp [Tensor.shared, h]
  · intro a
    simp [Tensor.shared]
    rfl

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared
    [Finite X] [Fintype I]
    {U : I → Y → K}
    (s : Finset S) (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.Res T M (U i))
    : (L.prod (shared (fun a : s => (a : S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  -- Sum the kernels at each input before introducing the control label.
  have sum_eq (y : Y) : ∑ i, U i y = ∑ x, T x * ∑ i, f i (x, y) := by
    simp only [fun i => (hf i).2, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hs : (L.prod M).supp ⊆ s := (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- With no support sites, all index pairs agree and the kernel sum is scalar.
    have hconst : Function.IsConst (fun p => ∑ i, f i p) := by
      intro p q
      rw [((L.prod M).coord_eq_on_iff hs p q).mp (by simp)]
    obtain ⟨c, hc⟩ := Function.isConst_iff_exists_forall_eq.mp hconst
    refine ⟨_, pure_const _ c, ?_⟩
    intro y
    simp [sum_eq, hc, Fintype.sum_prod_type, Tensor.shared]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1, p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
    · intro y
      -- A constant control label selects the corresponding kernel at every site.
      have diagonal (x : X) (i : I) : ∏ a, k a ((x, fun _ => i), y) = f i (x, y) := by
        rw [(hg i).2, ← Finset.prod_coe_sort s]
      rw [sum_eq, Fintype.sum_prod_type]
      simp only [tmul_apply, mul_assoc, ← Finset.mul_sum, sum_shared_mul, diagonal]

end OAI.NumberTheory.Transcendence.Tensor.Layout
