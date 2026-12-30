/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Ring
import Mathlib.Tactic.Linarith

/-!
# Image cuts for local operator ring
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

/-- Principal right ideals. -/
structure Cut (R : Type*) [Ring R] where
  carrier : Set R
  principal : ∃ f, carrier = Set.range (f * ·)

variable {R : Type*} [Ring R]

namespace Cut

instance : SetLike (Cut R) R where
  coe := carrier
  coe_injective := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

instance : PartialOrder (Cut R) := .ofSetLike (Cut R) R

variable {U V : Cut R} {f g x : R}

@[ext]
theorem ext (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V := SetLike.ext h

end Cut

def im (f : R) : Cut R := ⟨Set.range (f * ·), f, rfl⟩

variable {f g x y : R} {U V W : Cut R}

theorem mem_im : x ∈ im f ↔ ∃ y, f * y = x := Iff.rfl

theorem mul_mem_im (f x : R) : f * x ∈ im f := mem_im.mpr ⟨x, rfl⟩

theorem mem_im_self (f : R) : f ∈ im f := mem_im.mpr ⟨1, mul_one _⟩

namespace Cut

theorem exists_im (U : Cut R) : ∃ f, im f = U :=
  let ⟨f, h⟩ := U.principal
  ⟨f, SetLike.coe_injective h.symm⟩

@[simp]
theorem zero_mem (U : Cut R) : (0 : R) ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  exact mem_im.mpr ⟨0, mul_zero _⟩

theorem mul_mem (h : x ∈ U) (y : R) : x * y ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨a, rfl⟩ := mem_im.mp h
  rw [mul_assoc]
  exact mul_mem_im _ _

theorem add_mem (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  obtain ⟨b, rfl⟩ := mem_im.mp hy
  rw [← mul_add]
  exact mul_mem_im _ _

theorem neg_mem (hx : x ∈ U) : -x ∈ U := by simpa using mul_mem hx (-1)

theorem sub_mem (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U := by
  rw [sub_eq_add_neg]
  exact add_mem hx (neg_mem hy)

end Cut

theorem im_le : im f ≤ U ↔ f ∈ U := by
  refine ⟨fun h => h (mem_im_self _), ?_⟩
  intro h x hx
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact Cut.mul_mem h _

theorem test_im_zero (h : f * g = 0) (hx : x ∈ im g) : f * x = 0 := by
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact tail_zero h _

theorem mem_im_idem (hf : IsIdempotentElem f) : x ∈ im f ↔ f * x = x := by
  refine ⟨?_, fun h => mem_im.mpr ⟨_, h⟩⟩
  rw [mem_im]
  rintro ⟨a, rfl⟩
  exact tail hf _

instance : OrderTop (Cut R) where
  top := im 1
  le_top _ x _ := mem_im.mpr ⟨_, one_mul x⟩

instance : OrderBot (Cut R) where
  bot := im 0
  bot_le U := im_le.mpr U.zero_mem

@[simp]
theorem im_one : im (1 : R) = ⊤ := rfl
@[simp]
theorem im_zero : im (0 : R) = ⊥ := rfl

namespace Cut

@[simp]
theorem mem_top (x : R) : x ∈ (⊤ : Cut R) := mem_im.mpr ⟨_, one_mul x⟩

@[simp]
theorem mem_bot : x ∈ (⊥ : Cut R) ↔ x = 0 := by
  rw [← im_zero, mem_im]
  simp [eq_comm]

def map (f : R) (U : Cut R) : Cut R where
  carrier := (f * ·) '' (U : Set R)
  principal := by
    obtain ⟨g, rfl⟩ := U.exists_im
    use f * g
    change (f * ·) '' Set.range (g * ·) = _
    rw [← Set.range_comp]
    simp only [Function.comp_def, mul_assoc]

theorem mem_map : x ∈ map f U ↔ ∃ y ∈ U, f * y = x := Iff.rfl

theorem mem_map_of_mem (f : R) (h : x ∈ U) : f * x ∈ map f U := mem_map.mpr ⟨x, h, rfl⟩

theorem map_mono (f : R) : Monotone (map f) := by
  intro U V h x hx
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  exact mem_map_of_mem _ (h ha)

@[simp]
theorem map_im (f g : R) : map f (im g) = im (f * g) := by
  ext x
  simp [mem_map, mem_im, mul_assoc]

/-- Convenient predicate: `p` acts as identity on `U`. -/
def Fixed (U : Cut R) (p : R) : Prop := ∀ ⦃x⦄, x ∈ U → p * x = x

theorem fixed_im : (im g).Fixed f ↔ f * g = g := by
  refine ⟨fun h => h (mem_im_self _), ?_⟩
  intro h x hx
  obtain ⟨a, rfl⟩ := mem_im.mp hx
  exact tail h _

theorem Fixed.le (h : U.Fixed f) : U ≤ im f := fun _ hx => mem_im.mpr ⟨_, h hx⟩

structure Proj (U : Cut R) (p : R) : Prop where
  mem : p ∈ U
  fix : U.Fixed p

theorem Proj.idem (h : U.Proj f) : IsIdempotentElem f := h.fix h.mem
theorem Proj.im_eq (h : U.Proj f) : im f = U := le_antisymm (im_le.mpr h.mem) h.fix.le

theorem Proj.test (h : U.Proj f) : x ∈ U ↔ f * x = x := by rw [← h.im_eq, mem_im_idem h.idem]

theorem proj_of_pinv (h : f * y * f = f) : (im f).Proj (f * y) := ⟨mul_mem_im _ _, fixed_im.mpr h⟩

end Cut

/-- A pseudoinverse gives a projection onto the kernel of left multiplication. -/
private theorem mem_kernel_proj (h : f * y * f = f) :
    x ∈ im (1 - y * f) ↔ f * x = 0 := by
  constructor
  · exact test_im_zero (by rw [mul_sub, mul_one, ← mul_assoc, h, sub_self])
  · intro hx
    exact mem_im.mpr ⟨x, by rw [sub_mul, one_mul, mul_assoc, hx, mul_zero, sub_zero]⟩

variable [Lab R] {s t : Set ℕ}

def ker (f : R) : Cut R where
  carrier := {x | f * x = 0}
  principal := by
    obtain ⟨y, h⟩ := pinv f
    exact ⟨1 - y * f, Set.ext fun _ => (mem_kernel_proj h).symm⟩

@[simp]
theorem mem_ker : x ∈ ker f ↔ f * x = 0 := Iff.rfl

theorem ker_of_pinv (h : f * y * f = f) : ker f = im (1 - y * f) :=
  Cut.ext fun _ => (mem_kernel_proj h).symm

namespace Cut

theorem exists_proj (U : Cut R) : ∃ p, U.Proj p := by
  obtain ⟨f, rfl⟩ := U.exists_im
  obtain ⟨y, h⟩ := pinv f
  exact ⟨_, proj_of_pinv h⟩

def Local (U : Cut R) (s : Set ℕ) : Prop := ∃ f, On s f ∧ im f = U

theorem _root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.Lab.On.im (hf : On s f) : (im f).Local s :=
  ⟨_, hf, rfl⟩

theorem Local.mono (h : U.Local s) (hst : s ⊆ t) : U.Local t := by
  obtain ⟨_, hf, rfl⟩ := h; exact (hf.mono hst).im

theorem Local.map (h : U.Local s) (hf : On s f) : (map f U).Local s := by
  obtain ⟨_, hg, rfl⟩ := h; rw [map_im]; exact (hf.mul hg).im

theorem Local.proj (h : U.Local s) (hs : s.Nonempty) : ∃ p, On s p ∧ U.Proj p := by
  obtain ⟨_, hf, rfl⟩ := h
  obtain ⟨_, hy, he⟩ := hf.pinv hs
  exact ⟨_, hf.mul hy, proj_of_pinv he⟩

theorem local_top : (⊤ : Cut R).Local s := (Lab.on_one s).im

theorem _root_.OAI.NumberTheory.BSD.RADCOM.C08.Approx.Lab.On.ker
    (hf : On s f) (hs : s.Nonempty) : (ker f).Local s := by
  obtain ⟨_, hy, h⟩ := hf.pinv hs
  rw [ker_of_pinv h]
  exact ((Lab.on_one s).sub (hy.mul hf)).im

theorem Proj.ker_eq (h : V.Proj f) : ker (1 - f) = V :=
  ext fun _ => mem_ker.trans (one_sub_zero.trans h.test.symm)

/-- Intersect the image of g with a kernel by taking the image of its preimage. -/
private theorem inter_ker (g f : R) :
    (im g : Set R) ∩ (ker f : Set R) = (map g (ker (f * g)) : Set R) := by
  have pre : (ker (f * g) : Set R) = (g * ·) ⁻¹' (ker f : Set R) := by
    ext x
    simp [mul_assoc]
  change Set.range (g * ·) ∩ (ker f : Set R) = (g * ·) '' (ker (f * g) : Set R)
  rw [pre, Set.image_preimage_eq_inter_range, Set.inter_comm]

instance : Min (Cut R) where
  min U V := {
    carrier := (U : Set R) ∩ (V : Set R)
    principal := by
      obtain ⟨g, rfl⟩ := U.exists_im
      obtain ⟨p, hp⟩ := V.exists_proj
      rw [← hp.ker_eq, inter_ker]
      exact (map g (ker ((1 - p) * g))).principal
  }

instance : SemilatticeInf (Cut R) where
  inf := min
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h k _ hx := ⟨h hx, k hx⟩

@[simp]
theorem mem_inf : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

theorem im_inf_ker (g f : R) : im g ⊓ ker f = map g (ker (f * g)) :=
  SetLike.coe_injective (inter_ker g f)

theorem Local.inf (hU : U.Local s) (hV : V.Local s) (hs : s.Nonempty) : (U ⊓ V).Local s := by
  obtain ⟨_, hg, rfl⟩ := hU
  obtain ⟨_, hp, proj⟩ := hV.proj hs
  rw [← proj.ker_eq, im_inf_ker]
  have loc := ((Lab.on_one s).sub hp).mul hg
  exact (loc.ker hs).map hg

/-- Modulo U, membership in U + V means membership in the image of V. -/
private theorem sum_eq_ker (hp : U.Proj f) (hq : (map (1 - f) V).Proj g) :
    {x | ∃ a ∈ U, ∃ b ∈ V, a + b = x} = (ker ((1 - g) * (1 - f)) : Set R) := by
  symm
  ext x
  rw [SetLike.mem_coe, Set.mem_ofPred_eq, mem_ker, mul_assoc, one_sub_zero, ← hq.test, mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    refine ⟨x - b, hp.test.mpr ?_, b, hb, sub_add_cancel ..⟩
    rw [← one_sub_zero, mul_sub, he, sub_self]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, by rw [mul_add, one_sub_zero.mpr (hp.fix ha), zero_add]⟩

instance : Max (Cut R) where
  max U V := {
    carrier := {x | ∃ a ∈ U, ∃ b ∈ V, a + b = x}
    principal := by
      obtain ⟨p, hp⟩ := U.exists_proj
      obtain ⟨q, hq⟩ := (map (1 - p) V).exists_proj
      rw [sum_eq_ker hp hq]
      exact (ker ((1 - q) * (1 - p))).principal
  }

instance : Lattice (Cut R) where
  sup := max
  le_sup_left U V x hx := ⟨x, hx, 0, V.zero_mem, add_zero _⟩
  le_sup_right U V x hx := ⟨0, U.zero_mem, x, hx, zero_add _⟩
  sup_le _ _ _ h k _ := by
    rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem (h ha) (k hb)

theorem mem_sup : x ∈ U ⊔ V ↔ ∃ a ∈ U, ∃ b ∈ V, a + b = x := Iff.rfl

theorem map_sup (f : R) (U V : Cut R) : map f (U ⊔ V) = map f U ⊔ map f V := by
  refine le_antisymm ?_ (sup_le (map_mono _ le_sup_left) (map_mono _ le_sup_right))
  intro x hx
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := mem_map.mp hx
  exact mem_sup.mpr ⟨_, mem_map_of_mem f ha, _, mem_map_of_mem f hb, (mul_add ..).symm⟩

end Cut

theorem rk_mono (h : im f ≤ im g) : rk f ≤ rk g := by
  obtain ⟨x, rfl⟩ := mem_im.mp (im_le.mp h)
  exact Lab.mul_le_l _ _

/-- Rank of a cut. -/
def mass (U : Cut R) := rk U.exists_im.choose

theorem mass_nn (U : Cut R) : 0 ≤ mass U := Lab.rk_nn _

theorem mass_mono : Monotone (mass : Cut R → ℝ) := by
  intro U V h
  apply rk_mono
  rw [U.exists_im.choose_spec, V.exists_im.choose_spec]
  exact h

@[simp]
theorem mass_im (f : R) : mass (im f) = rk f :=
  (rk_mono (im f).exists_im.choose_spec.le).antisymm (rk_mono (im f).exists_im.choose_spec.ge)

@[simp]
theorem mass_top : mass (⊤ : Cut R) = 1 := by rw [← im_one, mass_im, Lab.rk_one]

@[simp]
theorem mass_bot : mass (⊥ : Cut R) = 0 := by rw [← im_zero, mass_im, Lab.rk_zero]

namespace Cut

/-- Rank-nullity on a principal right ideal. -/
theorem mass_inf_ker (U : Cut R) (f : R) : mass (U ⊓ ker f) + mass (map f U) = mass U := by
  obtain ⟨g, rfl⟩ := U.exists_im
  obtain ⟨y, h⟩ := pinv (f * g)
  rw [im_inf_ker, ker_of_pinv h, map_im, map_im, mass_im, mass_im, mass_im]
  apply le_antisymm
  · rw [add_comm]
    apply Lab.ker_le
    rw [← mul_assoc]
    exact (mem_kernel_proj h).mp (mem_im_self _)
  · rw [mul_sub, mul_one, ← mul_assoc g y]
    exact calc
      _ ≤ rk (g - g * y * (f * g)) + rk (g * y * (f * g)) := by
        simpa using Lab.add_le (g - g * y * (f * g)) (g * y * (f * g))
      _ ≤ _ := add_le_add le_rfl (Lab.mul_le_r _ _)

theorem mass_map_le (U : Cut R) (f : R) : mass (map f U) ≤ mass U :=
  (le_add_of_nonneg_left (mass_nn _)).trans (U.mass_inf_ker f).le

section
omit [Lab R]

@[simp]
theorem map_top (f : R) : map f ⊤ = im f := by rw [← im_one, map_im, mul_one]
@[simp]
theorem map_bot (f : R) : map f ⊥ = ⊥ := by rw [← im_zero, map_im, mul_zero]

theorem map_le_im (f : R) (U : Cut R) : map f U ≤ im f := (map_mono f le_top).trans (map_top _).le

theorem map_eq_bot (h : ∀ x ∈ U, f * x = 0) : map f U = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  exact mem_bot.mpr (h y hy)

theorem map_map (g f : R) (U : Cut R) : map g (map f U) = map (g * f) U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [map_im, map_im, map_im, mul_assoc]

end

theorem mass_inf_sup (U V : Cut R) : mass (U ⊓ V) + mass (U ⊔ V) = mass U + mass V := by
  obtain ⟨p, hp⟩ := V.exists_proj
  have hz : map (1 - p) V = ⊥ := map_eq_bot fun _ hx => one_sub_zero.mpr (hp.fix hx)
  have h := U.mass_inf_ker (1 - p)
  have k := (U ⊔ V).mass_inf_ker (1 - p)
  rw [hp.ker_eq] at h
  rw [map_sup, hz, sup_bot_eq, hp.ker_eq, inf_eq_right.mpr le_sup_right] at k
  linarith only [h, k]

theorem mass_sup_le (U V : Cut R) : mass (U ⊔ V) ≤ mass U + mass V :=
  (le_add_of_nonneg_left (mass_nn _)).trans (mass_inf_sup ..).le

theorem Local.rk_map (hU : U.Local s) (hf : On t f) (hd : Disjoint t s)
    : mass (Cut.map f U) = rk f * mass U := by
  obtain ⟨_, hg, rfl⟩ := hU
  rw [map_im, mass_im, mass_im, hf.rk_mul hg hd]

theorem Local.preserved (hU : U.Local s) (hf : On t f) (hd : Disjoint t s) : Cut.map f U ≤ U := by
  obtain ⟨_, hg, rfl⟩ := hU
  rw [map_im, (hf.comm hg hd).eq]
  exact im_le.mpr (mul_mem_im ..)

theorem inf_idem_preserved (hf : map f U ≤ U) (he : IsIdempotentElem f) : U ⊓ im f = map f U := by
  refine le_antisymm ?_ (le_inf hf (map_le_im ..))
  intro x hx
  exact mem_map.mpr ⟨_, hx.1, (mem_im_idem he).mp hx.2⟩

theorem Local.inf_idem (hU : U.Local s) (hf : On t f) (hd : Disjoint t s) (he : IsIdempotentElem f)
    : U ⊓ im f = Cut.map f U :=
  inf_idem_preserved (hU.preserved hf hd) he

variable {σ : Equiv.Perm ℕ}

theorem ren_mem_im : ren σ.symm x ∈ im f ↔ x ∈ im (ren σ f) := by
  rw [mem_im, mem_im]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨ren σ y, by rw [← map_mul, hy, Lab.ren_symm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ren σ.symm y, by rw [map_mul, Lab.symm_ren]⟩

/-- Rename cut. -/
def move (σ : Equiv.Perm ℕ) (U : Cut R) : Cut R where
  carrier := {x | ren σ.symm x ∈ U}
  principal := by
    obtain ⟨_, rfl⟩ := U.exists_im
    exact ⟨_, Set.ext fun _ => ren_mem_im⟩

theorem mem_move : x ∈ move σ U ↔ ren σ.symm x ∈ U := Iff.rfl

@[simp]
theorem move_im (σ : Equiv.Perm ℕ) (f : R) : move σ (im f) = im (ren σ f) := ext fun _ => ren_mem_im

@[simp]
theorem mass_move (σ : Equiv.Perm ℕ) (U : Cut R) : mass (move σ U) = mass U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [move_im, mass_im, mass_im, Lab.rk_ren]

theorem move_mono (σ : Equiv.Perm ℕ) : Monotone (move σ (R := R)) := fun _ _ h _ hx =>
  mem_move.mpr (h (mem_move.mp hx))

theorem Local.fixed (h : U.Local s) (hs : Set.EqOn σ id s) : move σ U = U := by
  obtain ⟨_, hf, rfl⟩ := h
  rw [move_im, hf.fixed hs]

theorem move_map (σ : Equiv.Perm ℕ) (f : R) (U : Cut R)
    : move σ (map f U) = map (ren σ f) (move σ U) := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [map_im, move_im, move_im, map_im, map_mul]

end Cut
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
