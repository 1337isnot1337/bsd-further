/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import Mathlib.Tactic.Linarith

/-!
# Rank monotonicity along pencils

Two commuting sections with jointly zero kernel do not decrease length,
in the sense that the sum of their images has length at least that of
the source, also after restriction to any cut. We need an infinite chain
of such sections, not merely one pair.

We pass from a local cut U to its image sU. Any deficit in the length of
sU + tU persists at the next index, while the length of the cut drops
by at least that deficit. This uses no supply of scalars.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} {ι : Type*}

/-- Commuting sections with jointly zero kernel, moving objects according
to an arbitrary shift of indices. -/
public structure MonoBin (X : ι → C.Ob) (σ : ι → ι) (s t : ι → C.Arr) : Prop where
  left (i) : s i :ₒ X i ⟶ X (σ i)
  right (i) : t i :ₒ X i ⟶ X (σ i)
  comm (i) : s (σ i) ⊚ t i = t (σ i) ⊚ s i
  mono (i) {x} : x ∈ (X i).full → s i x = 0 → t i x = 0 → x = 0

/-- This pair of arrows expands cuts (local length is bounded by length
of image sum, for every local length). -/
@[expose] public def Expands (X : C.Ob) (f g : C.Arr) : Prop :=
  ∀ (ℓ : C.LocLen) ⦃U⦄, ℓ.Local U → U ≤ X.full → ℓ U ≤ ℓ (f.map U ⊔ g.map U)

/-- In a commuting square, t carries the kernel of s into that of s'. -/
public theorem Arr.map_ker_le_of_square {s t s' t' : C.Arr}
    (mid : t.tgt = s'.src) (comm : s' ⊚ t = t' ⊚ s) : t.map s.ker ≤ s'.ker := by
  have ht : t.map s.ker ≤ s'.src.full := mid ▸ t.map_le_full _
  apply (Arr.map_eq_bot_iff ht).mp
  rw [← Arr.map_comp, comm, Arr.map_comp, Arr.map_ker, Arr.map_bot]

/-- A nonempty family of local cuts cannot lose a uniform positive
length to the kernel at each step. After n steps the initial length
bounds n times the common lower bound. -/
private lemma nonpos_of_kernel_bound {ℓ : C.LocLen} {d : ℝ} (P : C.Cut → Prop)
    {U : C.Cut} (hl : ℓ.Local U) (hu : P U)
    (step : ∀ V, ℓ.Local V → P V → ∃ f : C.Arr,
      V ≤ f.src.full ∧ P (f.map V) ∧ d ≤ ℓ (V ⊓ f.ker)) : d ≤ 0 := by
  have bound (n : ℕ) : n • d ≤ ℓ U := by
    induction n generalizing U with
    | zero => simpa using ℓ.nonneg hl
    | succ n ih =>
      obtain ⟨f, hf, hp, hk⟩ := step U hl hu
      rw [succ_nsmul, ← ℓ.map f hl hf]
      exact add_le_add (ih (hl.map f) hp) hk
  by_contra! hd
  obtain ⟨n, hn⟩ := exists_lt_nsmul hd (ℓ U)
  exact hn.not_ge (bound n)

namespace MonoBin

variable {X : ι → C.Ob} {σ : ι → ι} {s t : ι → C.Arr}

variable (p : MonoBin X σ s t)
include p

/-- Under s, the sum of the two images loses at least as much length as U.
Indeed, t embeds the kernel on U into the kernel on the sum. -/
private theorem deficit_le {ℓ : C.LocLen} (i : ι) {U : C.Cut}
    (hl : ℓ.Local U) (hU : U ≤ (X i).full) :
    ℓ U - ℓ ((s i).map U ⊔ (t i).map U) ≤
      ℓ ((s i).map U) -
        ℓ ((s (σ i)).map ((s i).map U) ⊔ (t (σ i)).map ((s i).map U)) := by
  let K := U ⊓ (s i).ker
  let W := (s i).map U ⊔ (t i).map U
  have hw : ℓ.Local W := (hl.map _).sup (hl.map _)
  have hbot : K ⊓ (t i).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (p.mono i (hU hx.1.1) hx.1.2.2 hx.2.2)
  have ht : ℓ ((t i).map K) = ℓ K := by
    have hk : K ≤ (t i).src.full := by
      rw [(p.right i).src]
      exact inf_le_left.trans hU
    simpa only [hbot, LocLen.zero, add_zero] using ℓ.map (t i) (U := K) hl.inf_left hk
  have mid := (p.right i).tgt.trans (p.left (σ i)).src.symm
  have hsub : (t i).map K ≤ W ⊓ (s (σ i)).ker :=
    le_inf (le_sup_of_le_right ((t i).map_mono inf_le_left))
      (((t i).map_mono inf_le_right).trans (Arr.map_ker_le_of_square mid (p.comm i)))
  have hker : ℓ K ≤ ℓ (W ⊓ (s (σ i)).ker) := ht.ge.trans (ℓ.mono hw.inf_left hsub)
  -- The next image sum is sW. Its length is at most ℓ W - ℓ K.
  have hnext := ℓ.gap_map_le (s (σ i)) hw (s (σ i)).ker
  rw [Arr.map_ker, ℓ.gap_bot, ℓ.gap_eq] at hnext
  unfold W at hnext hker
  rw [Arr.map_sup, ← Arr.map_comp (s (σ i)) (t i), p.comm, Arr.map_comp] at hnext
  linarith only [hker, hnext, ℓ.map (s i) hl (by rwa [(p.left i).src])]

/-- A commuting mono pencil expands every local cut. -/
public theorem expands (i : ι) : Expands (X i) (s i) (t i) := by
  intro ℓ U hl hU
  let d := ℓ U - ℓ ((s i).map U ⊔ (t i).map U)
  let P (V : C.Cut) := ∃ j, V ≤ (X j).full ∧ d ≤ ℓ V - ℓ ((s j).map V ⊔ (t j).map V)
  apply sub_nonpos.mp
  refine nonpos_of_kernel_bound P hl ⟨i, hU, le_rfl⟩ ?_
  rintro V hv ⟨j, hV, hd⟩
  have hs : V ≤ (s j).src.full := by rwa [(p.left j).src]
  refine ⟨s j, hs, ⟨σ j, (p.left j).tgt ▸ (s j).map_le_full V,
    hd.trans (p.deficit_le j hv hV)⟩, hd.trans ?_⟩
  rw [sub_le_iff_le_add', ← ℓ.map (s j) hv hs]
  exact add_le_add (ℓ.mono ((hv.map _).sup (hv.map _)) le_sup_left) le_rfl

end MonoBin

variable {ℓ : C.LocLen}

public theorem Expands.obj_le {X Y : C.Ob} {f g : C.Arr} (p : Expands X f g)
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) :
    ℓ.Local X.full → ℓ.Local Y.full → ℓ.obj X ≤ ℓ.obj Y :=
  fun hx hy => (p ℓ hx le_rfl).trans (ℓ.mono hy (sup_le
    (hf.tgt ▸ f.map_le_full _)
    (hg.tgt ▸ g.map_le_full _)))

/-- If postcomposing expands, the pair already expands. -/
public theorem Expands.of_postcomp {X : C.Ob} {f g h : C.Arr}
    (p : Expands X (h ⊚ f) (h ⊚ g)) :
    Expands X f g := by
  intro ℓ U hl hu
  have hv := (hl.map f).sup (hl.map g)
  have hi := p ℓ hl hu
  rw [Arr.map_comp, Arr.map_comp, ← Arr.map_sup] at hi
  exact hi.trans (ℓ.map_le h hv)


section Endo

open Arr

variable {X : C.Ob} {f g : C.Arr}
variable (hf : f :ₒ X ⟶ X) (hg : g :ₒ X ⟶ X)
variable (hc : f ⊚ g = g ⊚ f)
variable [ℓ.Strict] (hl : ℓ.Local X.full)

include hf hg hc hl

omit hf hc in
/-- On the quotient by a g-stable cut K, surjectivity of g forces
injectivity by equality of lengths. In particular K contains ker g. -/
private lemma ker_le_of_sup {K : C.Cut} (hk : K ≤ X.full)
    (hs : g.map K ≤ K) (hj : K ⊔ g.map X.full = X.full) : g.ker ≤ K := by
  have hcx : g.comap K ≤ X.full := hg.src ▸ comap_le_full _ _
  have h := ℓ.gap_map g hl (hg.src ▸ le_rfl) K
  rw [ℓ.gap_eq_sup (hl.map g) (hl.of_le hk), sup_comm, hj, ℓ.gap_of_ge hcx] at h
  have hle : K ≤ g.comap K := (map_le_iff_le_comap (by rwa [hg.src])).mp hs
  have fixed := ℓ.eq_of_le (hl.of_le hcx) hle (sub_right_inj.mp h).symm.le
  exact (ker_le_comap g K).trans fixed.ge

/-- For commuting endomorphisms, joint surjectivity implies joint
injectivity on objects of strict local length. Consider all g-stable
cuts K with K ⊔ im g = X. The map g induces an automorphism modulo K,
so its kernel lies in K. Passing to f(K) preserves both conditions
and loses at least the length of the joint kernel. -/
public theorem ker_inf_eq_bot_of_im_sup (h : f.im ⊔ g.im = X.full) :
    f.ker ⊓ g.ker = ⊥ := by
  unfold im at h
  rw [hf.src, hg.src] at h
  let P (K : C.Cut) := K ≤ X.full ∧ g.map K ≤ K ∧ K ⊔ g.map X.full = X.full
  have ft (U) : f.map U ≤ X.full := hf.tgt ▸ f.map_le_full U
  have gt : g.map X.full ≤ X.full := hg.tgt ▸ g.map_le_full _
  have hh : ℓ.Local f.ker := hl.of_le (hf.src ▸ f.ker_le_full)
  symm
  apply ℓ.eq_of_le hh.inf_left bot_le
  rw [LocLen.zero]
  refine nonpos_of_kernel_bound P hl ⟨le_rfl, gt, sup_eq_left.mpr gt⟩ ?_
  rintro K hK ⟨hk, hs, hj⟩
  refine ⟨f, by rwa [hf.src], ⟨ft K, ?_, ?_⟩, ?_⟩
  · rw [← map_comp, ← hc, map_comp]
    exact f.map_mono hs
  · refine le_antisymm (sup_le (ft _) gt) (h.ge.trans (sup_le ?_ le_sup_right))
    calc
      f.map X.full = f.map (K ⊔ g.map X.full) := congrArg f.map hj.symm
      _ = f.map K ⊔ g.map (f.map X.full) := by rw [Arr.map_sup, ← map_comp, hc, map_comp]
      _ ≤ _ := sup_le_sup le_rfl (g.map_mono (ft _))
  · have hker := ker_le_of_sup hg hl hk hs hj
    exact ℓ.mono hK.inf_left (le_inf (inf_le_right.trans hker) inf_le_left)

end Endo

end OAI.NumberTheory.BSD.RADCOM.Sheet
