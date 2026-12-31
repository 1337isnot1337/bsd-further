/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Core
public import OAI.NumberTheory.RankCircuits.Interpolation
public import OAI.NumberTheory.RankCircuits.W.Mesh
import OAI.NumberTheory.RankCircuits.W.Depth
import OAI.NumberTheory.RankCircuits.WCompiler

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum Set
open scoped Pointwise

namespace DC

variable {S : Scene}

def Negative {E : Type} (U : Set (FloorSpace E)) : Prop := ∃ a, a < 0 ∧ ∀ q ∈ U, q.fst < a

lemma negative_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (FloorSpace E)} (h : Negative U) {r : ℝ} (hr : 0 < r) : Negative (r • U) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨_, mul_neg_of_pos_of_neg hr ha,
    by rintro _ ⟨_,hq,rfl⟩; exact mul_lt_mul_of_pos_left (h _ hq) hr⟩

variable (F : Frame S)
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (e : Action S K A)

def Up (x : A) : Prop := ∀ U, IsCell U → Negative U → e.e F U x = 0

lemma up_iff_forward {x : A} : Up F e x ↔ e.Forward F x := by
  constructor
  · intro hx a ha
    have h := e.hsplit F ha.ne x
    rwa [hx _ (F.below_cell ha.ne) ⟨a, ha, fun _ hq => hq⟩, zero_add] at h
  · rintro hx U c ⟨a, ha, h⟩
    exact e.disjoint_range F c (F.above_cell ha.ne)
      (disjoint_left.mpr fun q hq => (h q hq).not_gt) (hx a ha)

def ups : Subalgebra K A where
  carrier := {x | Up F e x}
  add_mem' hx hy U c h := by rw [map_add, hx U c h, hy U c h, add_zero]
  mul_mem' hx hy := by
    apply (up_iff_forward F e).mpr
    exact ((up_iff_forward F e).mp hx).mul ((up_iff_forward F e).mp hy)
  algebraMap_mem' k U c := by
    rintro ⟨d, hd, h⟩
    have h0 : 0 ∉ U := fun hg => hd.not_gt (h _ hg)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h0, smul_zero]

def Static (x : A) : Prop := Up F e x ∧ ∀ U, IsCell U → PosBand U → e.e F U x = 0

/-- Lowering the cutoff from `b` to `a` preserves the projection of a static element
when `0 < a < b`. The intervening band contributes zero. -/
lemma Static.below_eq {x : A} (hx : Static F e x) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    e.e F (F.below b) x = e.e F (F.below a) x := by
  have cb := F.below_cell (ha.trans hab).ne'
  have band : PosBand (F.below b ∩ F.above a) :=
    ⟨a, b, ha, fun _ h => ⟨h.2, h.1⟩⟩
  have sub : F.below a ⊆ F.below b := fun _ h => lt_trans h hab
  rw [← e.hcut F cb ha.ne', hx.2 _ (cb.inter (F.above_cell ha.ne')) band,
    add_zero, inter_eq_self_of_subset_right sub]

lemma static_mul {x y : A} (hx : Static F e x) (hy : Static F e y) :
    Static F e (x * y) := by
  refine ⟨(ups F e).mul_mem hx.1 hy.1, ?_⟩
  rintro U c ⟨a, b, ha, h⟩
  -- Truncate above the output band, then lower both cutoffs to a / 2.
  let d := max a b
  have hd : 0 < d := ha.trans_le (le_max_left ..)
  have sub : U ⊆ F.below d := fun _ hq => (h hq).2.trans_le (le_max_right ..)
  obtain ⟨r, hr⟩ := exists_gt d
  have half := half_pos ha
  have lt : a / 2 < r := (half_lt_self ha).trans (lt_of_le_of_lt (le_max_left a b) hr)
  have low := F.below_cell half.ne'
  have fx := (up_iff_forward F e).mp hx.1
  have fy := (up_iff_forward F e).mp hy.1
  rw [← Action.trunc_left fy c hd sub hr, hx.below_eq F e half lt]
  rw [mul_comm, ← Action.trunc_left (fx.project low) c hd sub hr, hy.below_eq F e half lt]
  -- The sum of two frequencies below a / 2 lies strictly below the band.
  refine e.disjoint_range F c (F.below_cell ha.ne')
    (disjoint_left.mpr fun _ hq => (h hq).1.not_gt)
    (e.mul F low low (F.below_cell ha.ne') ?_ (e.idempotent F low y) (e.idempotent F low x))
  rintro _ ⟨q, hq, r, hr, rfl⟩
  exact (add_lt_add (show q.fst < a / 2 from hq) (show r.fst < a / 2 from hr)).trans_le
    (add_halves a).le

def statics : Subalgebra K A where
  carrier := {x | Static F e x}
  add_mem' hx hy :=
    ⟨(ups F e).add_mem hx.1 hy.1, fun U c h => by rw [map_add, hx.2 U c h, hy.2 U c h, add_zero]⟩
  mul_mem' := static_mul F e
  algebraMap_mem' k := ⟨
    (ups F e).algebraMap_mem k,
    fun U c h => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h.zero_notMem, smul_zero]
  ⟩

end DC

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open Set DeskTheory.Proof
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α β : Type} (w : World S p α)

lemma proj_ghost_dc (F : Frame S) {U} (c : IsCell U) (f) (j : ℤ) :
    W.ghost j (w.proj F U f) =
    w.M.act.e F (((p.val:ℝ)^j) • U) (w.x.val (fun a => W.ghost j (f a))) :=
  (w.M.ghost_e F c _ j).trans (congrArg _ (w.x.ghost_wval f j))

lemma vanishA_int (F : Frame S) {U} (c : IsCell U) (f : α → ℤ)
    (h : w.proj F U (fun a => (f a : Ainf p)) = 0) :
    w.M.act.e F U (w.x.val (fun a => (f a : Cp p))) = 0 := by
  have hh := congrArg (W.ghost 0) h
  rwa [w.proj_ghost_dc F c, zpow_zero, one_smul, map_zero,
    show (fun a => W.ghost 0 (f a : Ainf p)) = (fun a => (f a : Cp p)) from
      funext fun _ => map_intCast ..] at hh

/-- To prove forwardness, it suffices (at finite alphabet) to check the vanishing
of strictly negative projections at the A-level on a separating family. -/
lemma forward_of_sep [Finite α]
    (sep : ∀ (F : Frame S) (a b : α), a ≠ b →
      ∃ g : α → Cp p, DC.Up F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Forward := by
  intro F U c h f
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.ups F w.M.act).comap w.x.val)
    (fun a => W.ghost j (f a))
    (fun a b hn => sep F a b (by rintro rfl; exact hn rfl))
  exact hg _ (c.smul r) (DC.negative_smul h r)

/-- Signal vanishes on positive bands for any payload. -/
def Vanish (f : α → β) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U → ∀ g : β → Ainf p, w.proj F U (g ∘ f) = 0

/-- A separating family suffices, at A-level. -/
lemma vanish_of_static_sep [Finite α] {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b →
      ∃ g : α → Cp p, DC.Static F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Vanish f := by
  intro F U c h g
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.statics F w.M.act).comap w.x.val)
    (fun a => W.ghost j (g (f a)))
    (fun a b hn => sep F a b (fun eq => hn (congrArg (fun x => W.ghost j (g x)) eq)))
  exact hg.2 _ (c.smul r) (PosBand.smul (F := F) h r)

variable {w}

lemma Vanish.comp {γ : Type} {f : α → β}
    (h : w.Vanish f) (g : β → γ) : w.Vanish (g ∘ f) :=
  fun F U c p l => h F U c p (l ∘ g)

lemma Vanish.carry {γ : Type} {w' : World S p γ} {f : α → β} {g : γ → β}
    (h : w.Vanish f) (hc : w.Carries f w' g) : w'.Vanish g :=
  fun F U c p l => hc.zero F U c p.hBd l (h F U c p l)

/-- A separating family suffices, at W-level (integer payload tests). -/
lemma vanish_of_sep [Finite α] (hw : w.Forward) {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b → ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0) :
    w.Vanish f := by
  apply vanish_of_static_sep
  intro F a b hab
  obtain ⟨g, ne, h⟩ := sep F a b hab
  -- The same integer separator works on both sides of zero.
  refine ⟨fun i => (g i : Cp p), ⟨?_, ?_⟩, fun e => ne (Int.cast_injective e)⟩
  · exact fun U c neg => w.vanishA_int F c g (hw F U c neg _)
  · exact fun U c pos => w.vanishA_int F c g (h U c pos)

lemma Vanish.separate {f : α → β} (h : w.Vanish f)
    (F : Frame S) {a b} (ne : f a ≠ f b) :
    ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0 := by
  classical
  let t (x : β) : ℤ := if x = f b then 1 else 0
  exact ⟨t ∘ f, by simp [t, ne], fun U c hp => h F U c hp (fun x => (t x : Ainf p))⟩

lemma Vanish.prod [Finite α] {γ : Type} {f : α → β} {g : α → γ}
    (hf : w.Vanish f) (hg : w.Vanish g) (hw : w.Forward) :
    w.Vanish (fun a => (f a, g a)) :=
  vanish_of_sep hw fun F a b ne => by
    by_cases h : f a = f b
    · exact hg.separate F (fun h' => ne (Prod.ext h h'))
    · exact hf.separate F h

lemma vanish_pi [Finite α] {I : Type} {X : I → Type} (hw : w.Forward) {f : α → ∀ i, X i}
    (h : ∀ i, w.Vanish (fun a => f a i)) : w.Vanish f :=
  vanish_of_sep hw fun F _ _ ne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact (h i).separate F hi

lemma vanish_const [Finite α] (b : β) : w.Vanish (fun _ => b) :=
  vanish_of_static_sep w fun _ _ _ ne => (ne rfl).elim

lemma Vanish.quiet {f : α → β} (h : w.Vanish f) : w.Quiet f := by
  intro l k F U c p
  refine ⟨1, zero_lt_one, ?_⟩
  rw [h F U c p l]
  exact W.deep_zero

end OAI.NumberTheory.RankCircuits.Spectrum.World

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α A B : Type} {x : Desk P α}

lemma Vanish.world {f : α → A} (h : x.Vanish f) (v : FinPlace K) :
    (x.world v).Vanish f := h v

lemma vanish_const (x : Desk P α) (a : A) : x.Vanish (fun _ => a) :=
  have := x.finite
  fun _ => World.vanish_const _

variable [Probing P]

lemma Vanish.prod {f : α → A} {g : α → B}
    (hf : x.Vanish f) (hg : x.Vanish g) :
    x.Vanish (fun a => (f a, g a)) :=
  have := x.finite
  fun v => (hf.world v).prod (hg.world v) (x.forward v)

lemma vanish_pi {I : Type} {X : I → Type} {f : α → ∀ i, X i}
    (h : ∀ i, x.Vanish (fun a => f a i)) : x.Vanish f :=
  have := x.finite
  fun v => World.vanish_pi (x.forward v) (fun i => (h i).world v)

variable [Grading P]

/-- World vanishing at even one place forces zero entropy (for this signal). -/
lemma H_zero_of_vanish {f : α → A} (v : FinPlace K)
    (h : (x.world v).Vanish f) : x.H f = 0 := by
  obtain ⟨y, hy⟩ := Grading.image x f
  rw [← hy.e]
  apply Probing.quiet y v
  have := y.nonempty
  obtain ⟨g, hg⟩ :=
    (show Function.Injective ((↑) : Set.range f → A) from Subtype.val_injective).hasLeftInverse
  rw [← hg.id]
  exact ((h.carry (hy.carry v)).comp g).quiet

lemma Vanish.H_zero {f : α → A} (h : x.Vanish f) : x.H f = 0 :=
  H_zero_of_vanish Classical.ofNonempty (h.world _)

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
