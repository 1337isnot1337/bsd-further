/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Silk.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk

variable {F : Type*} [Field F] {G : Type*} [Group G] [MulSemiringAction G F]

/-- Invariance under every element of the subgroup. -/
def Quiet (H : Subgroup G) (x : F) : Prop := ∀ ⦃g⦄, g ∈ H → g • x = x

/-- Stability. -/
def Stays (H : Subgroup G) (R : Span F) : Prop :=
  ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, x ∈ R → g • x ∈ R

/-- Invariants in R (R need not be stable). -/
def hush (H : Subgroup G) (R : Span F) : Span F :=
  Span.ofPred (fun x => x ∈ R ∧ Quiet H x)
    ⟨zero_mem R, fun _ _ => smul_zero _⟩
    fun _ _ hx hy => ⟨sub_mem hx.1 hy.1, fun _ hg => by rw [smul_sub, hx.2 hg, hy.2 hg]⟩

variable {H : Subgroup G} {R S : Span F} {x y : F}

lemma mem_hush : x ∈ hush H R ↔ x ∈ R ∧ Quiet H x := Span.mem_ofPred

lemma box_hush (H : Subgroup G) (h : Box R) : Box (hush H R) where
  one := Span.one_le.mpr (mem_hush.mpr ⟨h.one_mem, fun _ _ => smul_one _⟩)
  over := Span.mul_le.mpr fun _ _ hx hy => by
    rw [mem_hush] at *
    exact ⟨h.mul_mem hx.1 hy.1, fun _ hg => by rw [smul_mul', hx.2 hg, hy.2 hg]⟩

/-- Only finitely many actions on R. -/
def Rolls (H : Subgroup G) (R : Span F) : Prop :=
  ((fun g : G => fun x : (R : Set F) => g • x.val) '' H).Finite

/-- Representatives for actions on R. -/
structure Tab (H : Subgroup G) (R : Span F) (t : Finset G) : Prop where
  one : 1 ∈ t
  mem : ∀ ⦃g⦄, g ∈ t → g ∈ H
  get : ∀ ⦃g⦄, g ∈ H → ∃ h ∈ t, ∀ ⦃x⦄, x ∈ R → g • x = h • x
  sep : ∀ ⦃g⦄, g ∈ t → ∀ ⦃h⦄, h ∈ t → (∀ ⦃x⦄, x ∈ R → g • x = h • x) → g = h

lemma Rolls.tab (h : Rolls H R) : ∃ t, Tab H R t := by
  let act (g : G) (x : (R : Set F)) := g • x.val
  -- Start with the identity and extend to one representative per action.
  obtain ⟨s, one, sub, eq, inj⟩ :=
    (Set.injOn_singleton act 1).exists_subset_injOn_subset_range_eq
      (Set.singleton_subset_iff.mpr H.one_mem)
  have fin : s.Finite := .of_finite_image (eq ▸ h) inj
  refine ⟨fin.toFinset, fin.mem_toFinset.mpr (one rfl),
    fun _ hg => sub (fin.mem_toFinset.mp hg), fun g hg => ?_, ?_⟩
  · have mem : act g ∈ act '' s := by
      rw [eq]
      exact Set.mem_image_of_mem act hg
    obtain ⟨k, hk, e⟩ := mem
    exact ⟨k, fin.mem_toFinset.mpr hk, fun x hx => congrFun e.symm ⟨x, hx⟩⟩
  · intro g hg k hk e
    exact inj (fin.mem_toFinset.mp hg) (fin.mem_toFinset.mp hk) (funext fun x => e x.property)

/-- A function constant on the fibers of a finite image also has finite image. -/
lemma finite_via {α β γ : Type*} {s : Set α} {f : α → β} (h : (f '' s).Finite)
    {g : α → γ} (hg : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → g a = g b) :
    (g '' s).Finite := by
  obtain ⟨t, sub, fin, eq⟩ := h.exists_subset_finite_image_eq (Set.Subset.refl _)
  apply (fin.image g).subset
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, e⟩ := eq.symm ▸ Set.mem_image_of_mem f ha
  exact ⟨b, hb, hg (sub hb) ha e⟩

/-- Suppose each fiber of a finite image has a factor in M that ensures P
throughout that fiber after multiplication by any element of M. The product
of one such factor per fiber satisfies P everywhere on s. -/
lemma product_over_image {α β : Type*} {s : Set α} {c : α → β}
    (fin : (c '' s).Finite) (M : Submonoid F) (P : α → F → Prop)
    (factor : ∀ i ∈ s, ∃ d ∈ M, ∀ e ∈ M, ∀ j ∈ s, c i = c j → P j (d * e)) :
    ∃ d ∈ M, ∀ j ∈ s, P j d := by
  classical
  letI := fin.fintype
  choose i hi eq using fun b : c '' s => b.property
  choose d hd works using fun b => factor (i b) (hi b)
  refine ⟨∏ b, d b, M.prod_mem (fun b _ => hd b), fun j hj => ?_⟩
  let b : c '' s := ⟨c j, Set.mem_image_of_mem _ hj⟩
  rw [← Finset.mul_prod_erase _ d (Finset.mem_univ b)]
  exact works b _ (M.prod_mem fun k _ => hd k) j hj (eq b)

lemma Rolls.of_code {β : Type*} {c : G → β} (h : (c '' H).Finite)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → c g = c k → ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    Rolls H R :=
  finite_via h fun _ hg _ hk e => funext fun x => sep hg hk e x.property

lemma Rolls.mono (h : Rolls H R) {J : Subgroup G} (hj : J ≤ H) (hs : S ≤ R) :
    Rolls J S :=
  of_code (h.subset (Set.image_mono hj))
    fun _ _ _ _ e x hx => congrFun e ⟨x,hs hx⟩

lemma Rolls.finite (h : Rolls H R) {β : Type*} {f : G → β}
    (hf : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H →
      (∀ ⦃x⦄, x ∈ R → g • x = k • x) → f g = f k) :
    (f '' H).Finite :=
  finite_via h fun _ hg _ hk e => hf hg hk fun x hx => congrFun e ⟨x,hx⟩

lemma Rolls.orbit (h : Rolls H R) (hx : x ∈ R) : ((fun g : G => g • x) '' H).Finite :=
  h.finite fun _ _ _ _ e => e hx

variable {t : Finset G}

/-- Bound by any finite encoding. -/
lemma Tab.bound (ht : Tab H R t) {ι : Type*} [Fintype ι] (P : G → ι → Prop)
    (total : ∀ ⦃g⦄, g ∈ H → ∃ i, P g i)
    (sep : ∀ ⦃g⦄, g ∈ H → ∀ ⦃k⦄, k ∈ H → ∀ ⦃i⦄, P g i → P k i →
      ∀ ⦃x⦄, x ∈ R → g • x = k • x) :
    t.card ≤ Fintype.card ι := by
  choose i hi using fun g : t => total (ht.mem g.property)
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective i fun g k e =>
    Subtype.ext (ht.sep g.property k.property (sep (ht.mem g.property) (ht.mem k.property)
      (hi g) (e.symm ▸ hi k)))

lemma Tab.trace (ht : Tab H R t) (hx : x ∈ R) :
    Quiet H (∑ g ∈ t, g • x) := by
  intro k hk
  choose j hj e using fun g (hg : g ∈ t) => ht.get (H.mul_mem hk (ht.mem hg))
  change MulSemiringAction.toRingHom G F k (∑ g ∈ t, g • x) = _
  rw [map_sum]
  refine Finset.sum_bij j hj ?_ ?_ ?_
  · intro g hg g' hg' he
    refine ht.sep hg hg' fun y hy => ?_
    apply MulAction.injective k
    beta_reduce
    rw [← mul_smul, ← mul_smul, e g hg hy, e g' hg' hy, he]
  · intro i hi
    obtain ⟨g,hg,eq⟩ := ht.get (H.mul_mem (H.inv_mem hk) (ht.mem hi))
    refine ⟨g,hg, ht.sep (hj g hg) hi fun y hy => ?_⟩
    rw [← e g hg hy, mul_smul, ← eq hy, mul_smul, smul_inv_smul]
  · intro g hg
    change k • (g • x) = _
    rw [← mul_smul, e g hg hx]

/-- Product over a whole orbit (without repetition). In particular if
there is only one non-unit in the orbit this is a unit times that element. -/
lemma quiet_product (h : ((fun g : G => g • x) '' H).Finite) :
    ∃ rest : Finset F, (∀ ⦃y⦄, y ∈ rest → y ≠ x ∧ ∃ g ∈ H, g • x = y) ∧
      Quiet H (x * (∏ y ∈ rest, y)) := by
  classical
  refine ⟨h.toFinset.erase x, fun y hy => ?_, ?_⟩
  · rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hy
    exact hy
  have hx : x ∈ h.toFinset := h.mem_toFinset.mpr ⟨1,H.one_mem, one_smul _ _⟩
  rw [Finset.mul_prod_erase _ (fun x => x) hx]
  have step {k : G} (hk : k ∈ H) {y} (hy : y ∈ h.toFinset) : k • y ∈ h.toFinset := by
    obtain ⟨g,hg,rfl⟩ := h.mem_toFinset.mp hy
    exact h.mem_toFinset.mpr ⟨k*g, H.mul_mem hk hg, mul_smul ..⟩
  intro k hk
  change MulSemiringAction.toRingHom G F k (∏ y ∈ _, y) = _
  rw [map_prod]
  exact Finset.prod_bij (fun y _ => k • y) (fun _ => step hk)
    (fun _ _ _ _ e => MulAction.injective k e)
    (fun y hy => ⟨k⁻¹ • y, step (H.inv_mem hk) hy, smul_inv_smul k y⟩)
    (fun _ _ => rfl)

private def boxRing (h : Box S) : Subring F where
  carrier := S
  zero_mem' := zero_mem _
  one_mem' := h.one_mem
  add_mem' := add_mem
  neg_mem' := neg_mem
  mul_mem' := h.mul_mem

private lemma inlay (ht : Tab H R t) (hr : Stays H R) (hs : Box S)
    (hm : Over S R) (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    ∃ v : Fin t.card → F, (∀ i, v i ∈ K) ∧ ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  classical
  let L : Subfield F := { boxRing hk.box with inv_mem' := hk.inv }
  let χ (g : t) : boxRing hs →* L := {
    toFun x := ⟨g.val • x.val, le (hg (ht.mem g.property) x.property)⟩
    map_one' := Subtype.ext (smul_one _)
    map_mul' _ _ := Subtype.ext (smul_mul' ..) }
  have inj : Function.Injective χ := by
    intro g k e
    have fixed : ∀ ⦃y⦄, y ∈ S → (k.val⁻¹ * g.val) • y = y := by
      intro y hy
      rw [mul_smul, inv_smul_eq_iff]
      exact congrArg Subtype.val (DFunLike.congr_fun e ⟨y, hy⟩)
    have eq := sep (H.mul_mem (H.inv_mem (ht.mem k.property)) (ht.mem g.property)) fixed
    refine Subtype.ext (ht.sep g.property k.property fun x hx => ?_)
    exact inv_smul_eq_iff.mp ((mul_smul ..).symm.trans (eq hx))
  -- Independent characters give a basis of evaluation columns over L.
  let col (x : boxRing hs) (g : t) := χ g x
  have span : Submodule.span L (Set.range col) = ⊤ :=
    (span_flip_eq_top_iff_linearIndependent (f := fun g => ⇑(χ g))).mpr
      ((linearIndependent_monoidHom (boxRing hs) L).comp χ inj)
  have basis := Submodule.exists_fun_fin_finrank_span_eq L (Set.range col)
  rw [span, finrank_top, Module.finrank_pi, Fintype.card_coe] at basis
  obtain ⟨u, hu, top, _⟩ := basis
  choose b hb using hu
  -- Resolve the identity coordinate, then pair it with the translates of x.
  obtain ⟨v, hv⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun L).mp top.ge
    (fun g : t => if g.val = 1 then 1 else 0)
  have delta (g : G) (h : g ∈ t) :
      ∑ i, g • (b i).val * (v i : F) = if g = 1 then 1 else 0 := by
    have e := congrArg L.subtype (congrFun hv ⟨g,h⟩)
    simpa [Finset.sum_apply, ← hb, col, χ, mul_comm] using e
  refine ⟨fun i => v i, fun i => (v i).property, fun x hx => ?_⟩
  refine ⟨fun i => ∑ g ∈ t, g • (x * (b i).val), fun i => ?_, ?_⟩
  · have hxb : x * (b i).val ∈ R := by
      rw [mul_comm]
      exact hm.mul_mem (b i).property hx
    exact mem_hush.mpr ⟨sum_mem fun _ h => hr (ht.mem h) hxb, ht.trace hxb⟩
  · simp only [Finset.sum_mul, smul_mul', mul_assoc]
    rw [Finset.sum_comm]
    calc
      _ = ∑ g ∈ t, g • x * (if g = 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun g h => ?_
        rw [← Finset.mul_sum, delta g h]
      _ = x := by simp [ht.one]

/-- Integral spanning family indexed by a table of automorphisms.
R needs to be stable, but not integrally closed or Noetherian. The
vectors need not themselves belong to R. -/
lemma Tab.spanning (ht : Tab H R t) (hr : Stays H R) (hb : Box R) :
    ∃ v : Fin t.card → F, ∀ x ∈ R,
      ∃ c : Fin t.card → F, (∀ i, c i ∈ hush H R) ∧ ∑ i, c i * v i = x := by
  have safe : Safe (⊤ : Span F) := ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩
  obtain ⟨v,_,hv⟩ := inlay ht hr hb hb.over hr (fun _ _ h => h) safe le_top
  exact ⟨v,hv⟩

/-- Galois descent into the same field. -/
lemma Rolls.descent (h : Rolls H R) (hr : Stays H R) (hs : Box S) (hm : Over S R)
    (hg : Stays H S)
    (sep : ∀ ⦃g⦄, g ∈ H → (∀ ⦃x⦄, x ∈ S → g • x = x) →
      ∀ ⦃x⦄, x ∈ R → g • x = x)
    {K : Span F} (hk : Safe K) (le : S ≤ K) :
    R ≤ K * hush H R := by
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv,span⟩ := inlay ht hr hs hm hg sep hk le
  rw [mul_comm]
  intro x hx
  obtain ⟨_,hc,rfl⟩ := span x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (hv i)

lemma Rolls.small (h : Rolls H R) (hr : Stays H R) (hb : Box R) :
    ∃ s : Finset F, R ≤ hush H R * hull s := by
  classical
  obtain ⟨_,ht⟩ := h.tab
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  refine ⟨Finset.univ.image v, fun x hx => ?_⟩
  obtain ⟨_,hc,rfl⟩ := hv x hx
  exact sum_mem fun i _ => Span.mul_mem (hc i) (mem_hull (Finset.mem_image_of_mem v (Finset.mem_univ i)))

lemma Tab.dependent (ht : Tab H R t) (hr : Stays H R) (hb : Box R)
    {n : ℕ} (hn : t.card < n) (f : Fin n → F) (hf : ∀ i, f i ∈ R) :
    ∃ c : Fin n → F, (∀ i, c i ∈ hush H R) ∧ (∃ i, c i ≠ 0) ∧ ∑ i, c i * f i = 0 := by
  obtain ⟨v,hv⟩ := ht.spanning hr hb
  choose a ha e using fun i => hv _ (hf i)
  let A := boxRing (box_hush H hb)
  obtain ⟨c, hc, i, hn'⟩ := Fintype.not_linearIndependent_iff.mp
    fun h : LinearIndependent A fun i j => (⟨a i j, ha i j⟩ : A) =>
      hn.not_ge (by simpa using h.fintype_card_le_finrank)
  refine ⟨fun i => (c i : F), fun i => (c i).property,
    ⟨i, fun E => hn' (Subtype.ext E)⟩, ?_⟩
  have z (j) : ∑ i, (c i : F) * a i j = 0 := by
    simpa using congrArg A.subtype (congrFun hc j)
  simp_rw [← e, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,z]

end OAI.NumberTheory.RankCircuits.XL.Fiber
