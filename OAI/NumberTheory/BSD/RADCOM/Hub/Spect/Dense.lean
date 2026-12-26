/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Slicing
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Lattice
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet Ob

namespace Sheet
variable
  {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  {T P : C.Ob} {D : C.Cut} {n : ℕ} {K K' : Fin n → C.Cut} {r : ℝ}

@[fun_prop] private theorem cont_slice
    {ι : Type*} [TopologicalSpace ι]
    {a b M : ι → C.Cut} {Z : ι → Fin n → C.Cut} (ha : Continuous a) (hb : Continuous b)
    (hM : Continuous M) (hZ : ∀ j, Continuous fun i => Z i j)
    : Continuous fun i => spectSlice T P D K (a i) (b i) (M i) (Z i) := by
  unfold spectSlice
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    fun_prop
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    fun_prop

private theorem spect_of_closure
    {s : Set C.Cut} {a b : C.Cut} (ha : a ∈ closure s) (hb : b ∈ closure s) (ab : a ≤ b)
    (hs : ∀ x ∈ s, ∀ y ∈ s, SpectBetween T P D K K' r (x ⊓ y) y)
    : SpectBetween T P D K K' r a b := by
  intro M Z ml mu zl zu
  let lo (p : C.Cut × C.Cut) := p.1 ⊓ p.2
  let cl (p : C.Cut × C.Cut) (X : C.Cut) := P.full * lo p ⊔ (X ⊓ P.full * p.2)
  let val (L : Fin n → C.Cut) (p : C.Cut × C.Cut) :=
    len (spectSlice T P D L (lo p) p.2 (cl p M) (fun j => cl p (Z j)))
  have closed : IsClosed {p | |val K p - val K' p| ≤ r*(len p.2 - len (lo p))} := by
    unfold val cl lo
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hc : (a, b) ∈ closure (s ×ˢ s) := by rw [closure_prod_eq]; exact ⟨ha, hb⟩
  have h : |val K (a,b) - val K' (a,b)| ≤ r * (len b - len (lo (a, b))) := by
    refine closure_minimal ?_ closed hc
    rintro p ⟨x, y⟩
    have l (X) : P.full * lo p ≤ cl p X := le_sup_left
    have u (X) : cl p X ≤ P.full * p.2 := sup_le (mul_le_mul' le_rfl inf_le_right) inf_le_right
    exact hs _ x _ y _ (fun j => cl p (Z j)) (l M) (u M) (fun j => l (Z j)) (fun j => u (Z j))
  have fix (X) (xl : P.full * a ≤ X) (xu : X ≤ P.full * b) : cl (a, b) X = X := by
    simp only [cl, lo, inf_eq_left.mpr ab, inf_eq_left.mpr xu, sup_eq_right.mpr xl]
  unfold val at h
  rw [fix M ml mu, funext (fun j => fix (Z j) (zl j) (zu j)),
      show lo (a, b) = a from inf_eq_left.mpr ab]
    at h
  exact h

end Sheet
namespace Coh

variable
  (W : Coh) [W.Strict] [W.Trimmed] [W.Dense]
  {T P : W.G.Ob} {D : W.G.Cut} {n : ℕ} {K K' : Fin n → W.G.Cut} {r : ℝ}

theorem spectBound_of_bundle
    (d : D ≤ (T * P).full) (k : ∀ j, K j ≤ T.full) (k' : ∀ j, K' j ≤ T.full)
    (h : ∀ A, W.Bundle A → SpectAt T P D K K' r (W.η.ob A))
    : SpectBound T P D K K' r := by
  apply spectBound_of_on d k k' (W.η.ob '' {A | W.Bundle A})
  · intro X
    obtain ⟨A, lo, hi, f, host, hl, hf, i⟩ := Trimmed.interval (W := W) X
    exact ⟨_, ⟨A, host.bundle, rfl⟩, lo, hi, f, hl, host.le, hf, i⟩
  · rintro _ ⟨A, hA, rfl⟩ a b ab hb
    have vb : W.Visible A b := Dense.visible ⟨hA, hb⟩
    have va : W.Visible A a := Dense.visible ⟨hA, ab.trans hb⟩
    apply spect_of_closure va.mem_closure vb.mem_closure ab
    rintro x (hx : W.Reg A x) y (hy : W.Reg A y)
    have hz := hy.reg_incl_comap (hx.inf hy)
    have H := h _ hz.bundle_post
    rw [hz.eta_post, hy.eta_pre] at H
    have H' := (spectAt_iff_between d k k' ((W.η.ob A).valid_slice (x ⊓ y) y)).mp H
    rw [lo_slice inf_le_right hy.le, hi_slice hy.le] at H'
    exact H'

end Coh
end OAI.NumberTheory.BSD.RADCOM
