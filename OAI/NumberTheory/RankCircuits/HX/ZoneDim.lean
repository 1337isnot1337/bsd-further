/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Zone
import Mathlib.Tactic.Linarith
public import Mathlib.Order.ModularLattice

/-!
# Detection, dimensions and rank-nullity for zones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

namespace Zone

variable {U V : C.Zone A}

/-- Directed leak: cost to further restrict U to be in V. -/
@[legal_def 3] def leak (U V : C.Zone A) : G.R := U.dim - (U ⊓ V).dim

theorem leAt_iff_vanish : U ⊆[s] V ↔ s.Vanish (U.leak V) := by
  have h : U ⊓ V ≤ U := inf_le_left
  refine Iff.trans ?_ (C.detect s _ _ (by intro x hx; exact h hx))
  constructor
  · intro g x hx
    exact mem_inf.mpr ⟨hx,g hx⟩
  · intro g x hx
    exact (mem_inf.mp (g hx)).2

@[simp] theorem leak_eq_zero : U.leak V = 0 ↔ U ≤ V := by
  rw [← vanish_top, ← leAt_iff_vanish, leAt_top]

theorem dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  C.length_mono _ _ (by intro x hx; exact h hx)

theorem eq_of_le_of_dim_ge (h : U ≤ V) (d : V.dim ≤ U.dim) : U = V :=
  le_antisymm h (leak_eq_zero.mp (by
    rw [leak,inf_eq_right.mpr h, sub_eq_zero]
    exact le_antisymm d (dim_mono h)))

theorem leak_nonneg (U V : C.Zone A) : 0 ≤ U.leak V :=
  sub_nonneg.mpr (dim_mono inf_le_left)

theorem dim_ker_add_image (U : C.Zone A) (f : kx.Arr A B) :
    (U.ker f).dim + (U.image f).dim = U.dim :=
  C.rank_length ..

@[simp] theorem image_bot (f : kx.Arr A B) : (⊥ : C.Zone A).image f = ⊥ := by
  ext
  simp [hx_mem,eq_comm]

@[simp] theorem ker_bot (f : kx.Arr A B) : (⊥ : C.Zone A).ker f = ⊥ := by
  ext
  simp +contextual

@[simp] theorem dim_bot : (⊥ : C.Zone A).dim = 0 := by
  simpa using dim_ker_add_image (⊥ : C.Zone A) (Knobs.id _)

theorem dim_nonneg (U : C.Zone A) : 0 ≤ U.dim :=
  dim_bot ▸ dim_mono (bot_le (a := U))

@[simp] theorem dim_eq_zero : U.dim = 0 ↔ U = ⊥ :=
  ⟨fun h => (eq_of_le_of_dim_ge bot_le (by rw [dim_bot,h])).symm,
    by rintro rfl; exact dim_bot⟩

theorem dim_image_le (U : C.Zone A) (f : kx.Arr A B) : (U.image f).dim ≤ U.dim :=
  (le_add_of_nonneg_left (dim_nonneg _)).trans_eq (dim_ker_add_image U f)

theorem image_le_iff {f : kx.Arr A B} {V : C.Zone B} :
    U.image f ≤ V ↔ ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x ∈ₕ V := by
  simp [le_iff,hx_mem]

theorem act_mem_image {x : C.Pin s A} (f : kx.Arr A B) (hx : x ∈ₕ U) :
    C.act f x ∈ₕ U.image f := mem_image.mpr ⟨_,hx,rfl⟩

theorem image_mono (f : kx.Arr A B) (h : U ≤ V) : U.image f ≤ V.image f :=
  image_le_iff.mpr fun _ hx => act_mem_image f (h hx)

/-- Dimension is preserved by monomorphisms on U, checked by kernel. -/
theorem dim_image_of_inj {f : kx.Arr A B}
    (h : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x = 0 → x = 0) :
    (U.image f).dim = U.dim := by
  have g : U.ker f = ⊥ := by
    apply le_antisymm _ bot_le
    rw [le_iff]
    simpa using h
  simpa [g] using dim_ker_add_image U f

theorem dim_eq_of_image (V : C.Zone B) (f : kx.Arr A B)
    (he : U.image f = V)
    (hinj : ∀ ⦃x : C.Pin ⊤ A⦄, x ∈ₕ U → C.act f x = 0 → x = 0) :
    U.dim = V.dim := by rw [← he, dim_image_of_inj hinj]

@[simp] theorem exists_mem (U : C.Zone A) : ∃ x : C.Pin s A, x ∈ₕ U := ⟨0,U.zero_mem⟩

@[simp] theorem prod_image_fst (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.fst ..) = U := by
  ext
  simp [hx_mem, Pin.exists_pair]

@[simp] theorem prod_image_snd (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).image (Knobs.snd ..) = V := by
  ext
  simp [hx_mem, Pin.exists_pair]

/-- The difference map on pairs has image the sum of the two zones. -/
theorem joint_image (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    (U.prod V).image (f.comp (Knobs.fst A B) - Knobs.snd A B) = U.image f ⊔ V := by
  ext x
  simp [hx_mem, Pin.exists_pair]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, _, V.neg_mem hb, (sub_eq_add_neg ..).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨_, _, ⟨ha, V.neg_mem hb⟩, by simp⟩

/-- The first projection of the kernel is the restricted preimage. -/
theorem joint_kernel (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    ((U.prod V).ker (f.comp (Knobs.fst A B) - Knobs.snd A B)).image (Knobs.fst A B) =
      U.whereIn f V := rfl

/-- The first projection is injective on the kernel, where the second coordinate is f(x). -/
theorem joint_kernel_ker_fst (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    ((U.prod V).ker (f.comp (Knobs.fst A B) - Knobs.snd A B)).ker (Knobs.fst A B) = ⊥ := by
  apply le_antisymm _ bot_le
  intro s z hz
  obtain ⟨h, hx⟩ := mem_ker.mp hz
  rw [act_fst] at hx
  have hy : C.act f z.fst = z.snd := by
    simpa only [act_sub_map, act_comp, act_fst, act_snd, sub_eq_zero] using (mem_ker.mp h).2
  rw [mem_bot]
  apply Pin.ext
  · rw [hx, Pin.fst_zero]
  · rw [← hy, hx, act_zero, Pin.snd_zero]

theorem prod_ker_snd_image_fst (U : C.Zone A) (V : C.Zone B) :
    ((U.prod V).ker (Knobs.snd A B)).image (Knobs.fst A B) = U := by
  ext x
  simp [hx_mem, Pin.exists_pair]

theorem whereIn_bot (U : C.Zone A) (f : kx.Arr A B) : U.whereIn f ⊥ = U.ker f := by
  ext x
  simp

section
variable {M : Type*} [AddZeroClass M] (w : ∀ {A}, C.Zone A → M)
  (h0 : ∀ A, w (⊥ : C.Zone A) = 0)
include h0

/-- Rank-nullity for the second projection gives product additivity in the order U, V. -/
theorem rank_prod
    (rank : ∀ {A B} (U : C.Zone A) (f : kx.Arr A B),
      w (U.ker f) + w (U.image f) = w U)
    (U : C.Zone A) (V : C.Zone B) : w (U.prod V) = w U + w V := by
  have inj : ((U.prod V).ker (Knobs.snd A B)).ker (Knobs.fst A B) = ⊥ := by
    apply le_antisymm _ bot_le
    rw [le_iff]
    simp +contextual [Pin.forall_pair]
  have first := rank ((U.prod V).ker (Knobs.snd A B)) (Knobs.fst A B)
  rw [inj, h0, zero_add, prod_ker_snd_image_fst] at first
  rw [← rank (U.prod V) (Knobs.snd A B), prod_image_snd, ← first]

/-- Rank-nullity alone is equivalent to the restricted preimage identity. -/
theorem rank_iff_whereIn :
    (∀ {A B} (U : C.Zone A) (f : kx.Arr A B), w (U.ker f) + w (U.image f) = w U) ↔
    (∀ {A B} (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B),
      w (U.whereIn f V) + w (U.image f ⊔ V) = w U + w V) := by
  constructor
  · intro rank A B U f V
    let g := f.comp (Knobs.fst A B) - Knobs.snd A B
    have first := rank ((U.prod V).ker g) (Knobs.fst A B)
    rw [joint_kernel_ker_fst, h0, zero_add, joint_kernel] at first
    rw [first, ← joint_image, rank, rank_prod (@w) h0 rank]
  · intro restrict A B U f
    simpa only [whereIn_bot, sup_bot_eq, h0, add_zero] using restrict U f ⊥

/-- Grading and product subadditivity are the single bound for a restricted preimage
and an enlarged image. No sign condition on the weight is needed. -/
theorem grade_iff_whereIn [Preorder M] [AddLeftMono M] [AddRightMono M] :
    ((∀ {A B} (U : C.Zone A) (f : kx.Arr A B), w (U.ker f) + w (U.image f) ≤ w U) ∧
     (∀ {A B} (U : C.Zone A) (V : C.Zone B), w (U.prod V) ≤ w U + w V)) ↔
    (∀ {A B} (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B),
      w (U.whereIn f V) + w (U.image f ⊔ V) ≤ w U + w V) := by
  constructor
  · rintro ⟨grade, prod_le⟩ A B U f V
    let g := f.comp (Knobs.fst A B) - Knobs.snd A B
    have first := grade ((U.prod V).ker g) (Knobs.fst A B)
    rw [joint_kernel_ker_fst, h0, zero_add, joint_kernel] at first
    rw [← joint_image]
    exact (add_le_add_left first _).trans ((grade (U.prod V) g).trans (prod_le U V))
  · intro restrict
    have grade {A B} (U : C.Zone A) (f : kx.Arr A B) :
        w (U.ker f) + w (U.image f) ≤ w U := by
      simpa only [whereIn_bot, sup_bot_eq, h0, add_zero] using restrict U f ⊥
    refine ⟨grade, ?_⟩
    intro A B U V
    -- The coordinate inclusions have disjoint images and span the product.
    have disjoint : U.whereIn (Knobs.inl A B) (V.image (Knobs.inr A B)) = ⊥ := by
      apply le_antisymm _ bot_le
      intro s x hx
      obtain ⟨y, _, he⟩ := mem_image.mp (mem_whereIn.mp hx).2
      rw [act_inr, act_inl, Pin.pair_inj] at he
      exact mem_bot.mpr he.1.symm
    have span : U.image (Knobs.inl A B) ⊔ V.image (Knobs.inr A B) = U.prod V := by
      apply le_antisymm
      · apply sup_le
        · apply image_le_iff.mpr
          simp
        · apply image_le_iff.mpr
          simp
      · intro s z hz
        obtain ⟨hx, hy⟩ := mem_prod.mp hz
        exact mem_sup.mpr ⟨_, act_mem_image _ hx, _, act_mem_image _ hy, z.eta⟩
    have inj : V.ker (Knobs.inr A B) = ⊥ := by
      apply le_antisymm _ bot_le
      intro s y hy
      simpa using (mem_ker.mp hy).2
    have right := grade V (Knobs.inr A B)
    rw [inj, h0, zero_add] at right
    have bound := restrict U (Knobs.inl A B) (V.image (Knobs.inr A B))
    rw [disjoint, h0, zero_add, span] at bound
    exact bound.trans (add_le_add_right right _)

end

@[simp] theorem dim_prod (U : C.Zone A) (V : C.Zone B) :
    (U.prod V).dim = U.dim + V.dim :=
  rank_prod (@dim G kx C) (fun _ => dim_bot) dim_ker_add_image U V

theorem dim_whereIn_add_sup (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    (U.whereIn f V).dim + (U.image f ⊔ V).dim = U.dim + V.dim :=
  (rank_iff_whereIn (@dim G kx C) (fun _ => dim_bot)).mp dim_ker_add_image U f V

theorem dim_inf_add_sup (U V : C.Zone A) :
    (U ⊓ V).dim + (U ⊔ V).dim = U.dim + V.dim := by
  have cut : U.whereIn (Knobs.id A) V = U ⊓ V := by
    ext x
    simp
  have im : U.image (Knobs.id A) = U := by
    ext x
    simp [mem_image]
  simpa only [cut, im] using U.dim_whereIn_add_sup (Knobs.id A) V

theorem leak_eq (U V : C.Zone A) : U.leak V = (U ⊔ V).dim - V.dim := by
  unfold leak
  linarith [dim_inf_add_sup U V]

instance : IsModularLattice (C.Zone A) where
  sup_inf_le_assoc_of_le := by
    intro U V W h s a ha
    obtain ⟨z,g⟩ := mem_inf.mp ha
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp z
    exact mem_sup.mpr ⟨_, hx, _, mem_inf.mpr ⟨hy, by simpa using W.sub_mem g (h hx)⟩, rfl⟩

/-- Loss when cutting down by an equation. -/
theorem dim_whereIn (U : C.Zone A) (f : kx.Arr A B) (V : C.Zone B) :
    (U.whereIn f V).dim = U.dim - (U.image f).leak V := by
  rw [leak_eq]
  linarith only [U.dim_whereIn_add_sup f V]

end Zone
end OAI.NumberTheory.RankCircuits.HX
