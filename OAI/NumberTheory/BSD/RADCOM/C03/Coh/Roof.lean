/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalSub
import OAI.NumberTheory.BSD.RADCOM.Cat.StrictZero

/-!
# Roofs

API for the presentations in normal form. Two objects are equal if
their roofs match on source, kernel and image by η (`roof_detect`).
For a torsion object, the roof is literally the quotient projection
of its bundle source by the kernel.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
variable [W.Strict]

@[simp,wt] theorem roof_tgt (A) : (W.roof A).tgt = A := Strict.roof_tgt A

theorem roof_on (A) : W.roof A :ₒ (W.roof A).src ⟶ A := by wt

@[wt] theorem roof_src (A) : W.Bundle (W.roof A).src := Strict.roof_src A

@[wt] theorem roof_epi (A) : (W.roof A).Epi := Strict.roof_epi A

theorem roof_id (h : W.Bundle A) : W.roof A = A.id := Strict.roof_id h

theorem rename {i : W.G.Arr} (hf : f :ₒ A ⟶ B)
    (e : f.Epi) (a : W.Bundle A) (h : i.Iso) (s : i.src = W.η.ob B) :
    ∃ g : W.C.Arr, g.src = B ∧ g.Iso ∧ W.η.arr g = i ∧
      (¬ W.Bundle B → g ⊚ f = W.roof g.tgt) := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.rename e a h s

theorem compare (hf : f :ₒ A ⟶ B) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → f ⊚ W.roof A = W.roof B) :
    f = A.id := by
  obtain ⟨rfl,rfl⟩ := hf
  exact Strict.compare i e sq

theorem compare_ob (hf : f :ₒ A ⟶ B) (i : f.Iso) (e : W.η.arr f = (W.η.ob A).id)
    (sq : ¬ W.Bundle A → f ⊚ W.roof A = W.roof B) :
    A = B := by
  rw [← hf.tgt, W.compare hf i e sq, Ob.tgt_id]

theorem roof_mul (h : ¬ W.Bundle (A * B)) :
    W.roof (A * B) = W.roof A * W.roof B := Strict.roof_mul h

theorem roof_plus (A B) : W.roof (A ⊞ B) = W.roof A ⊞ W.roof B :=
  Strict.roof_plus A B

theorem roof_quot (u : U ≤ A.full) (h : ¬ W.Bundle (A.quot U)) :
    W.roof (A.quot U) = A.proj U ⊚ W.roof A :=
  Strict.roof_quot u h

theorem roof_sub (u : U ≤ A.full) (h : ¬ W.Bundle (A.sub U)) :
    A.incl U ⊚ W.roof (A.sub U) = W.roof A ⊚ (W.roof A).src.incl ((W.roof A).comap U) :=
  Strict.roof_sub u h

/-- Two epimorphisms from the same source agree if their kernels and generic
maps agree and each presents its target via the source roof whenever that
target is not a bundle. -/
theorem epi_eq_of_ker {D : W.C.Ob} (hf : f :ₒ D ⟶ A) (hg : g :ₒ D ⟶ B)
    (ef : f.Epi) (eg : g.Epi) (k : f.ker = g.ker) (e : W.η.arr f = W.η.arr g)
    (rf : ¬ W.Bundle A → W.roof A = f ⊚ W.roof D)
    (rg : ¬ W.Bundle B → W.roof B = g ⊚ W.roof D) :
    f = g := by
  have s := hg.src.trans hf.src.symm
  have iso := Arr.iso_outOf eg ef s k.symm
  have sq := Arr.outOf_comp ef s k.le
  have on : g.outOf f :ₒ A ⟶ B := by wt
  have generic : W.η.arr (g.outOf f) = (W.η.ob A).id := by
    apply (W.η.epi_arrT ef).cancel (by wt) (by wt)
    rwₒ [← W.η.arr_compT, sq, Arr.id_comp, e]
  have roofs (n : ¬ W.Bundle A) : g.outOf f ⊚ W.roof A = W.roof B := by
    rw [rf n, ← Arr.comp_assoc, sq, rg ((W.bundle_iso on iso).not.mp n)]
  rwa [W.compare on iso generic roofs, Arr.id_comp hf.tgt] at sq

private theorem roof_comp_src (s : (W.roof A).src = B) :
    W.roof A = W.roof A ⊚ W.roof B := by
  subst B
  rw [W.roof_id (W.roof_src A), Arr.comp_id rfl]

theorem roof_detect (s : (W.roof A).src = (W.roof B).src)
    (k : (W.roof A).ker = (W.roof B).ker)
    (e : W.η.arr (W.roof A) = W.η.arr (W.roof B)) : A = B := by
  have eq := W.epi_eq_of_ker (W.roof_on A) ⟨s.symm, W.roof_tgt B⟩
    (W.roof_epi A) (W.roof_epi B) k e
    (fun _ => W.roof_comp_src rfl) (fun _ => W.roof_comp_src s.symm)
  simpa using congrArg Arr.tgt eq

theorem proj_eq_roof (e : W.η.arr ((W.roof A).src.proj (W.roof A).ker) =
    W.η.arr (W.roof A)) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  have u := (W.roof A).ker_le_full
  exact W.epi_eq_of_ker (Ob.proj_on ..) (W.roof_on A) (Ob.epi_proj ..)
    (W.roof_epi A) (Ob.ker_proj u) e (W.roof_quot u)
    (fun _ => W.roof_comp_src rfl)

namespace Tor
variable {W}

omit [W.Strict] in
theorem eta_arr_zero (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).zero 0 := by
  rw [← h.eta]
  rwₒ [Arr.eq_zero_iff_im]
  have := (W.η.arr f).im_le_full
  rwa [W.η.tgt_arr, t, h.eta, Ob.full_zero, le_bot_iff] at this

omit [W.Strict] in
theorem eta_proj_ker (h : W.Tor A) (t : f.tgt = A) :
    W.η.arr f = (W.η.ob f.src).proj (W.η.cut f.ker) := by
  rw [W.η.cut_kerT, h.eta_arr_zero t, Ob.ker_zero, Ob.proj_full]

theorem proj_roof (h : W.Tor A) :
    (W.roof A).src.proj (W.roof A).ker = W.roof A := by
  apply W.proj_eq_roof
  rw [W.η.arr_projT (W.roof A).ker_le_full]
  exact (h.eta_proj_ker (W.roof_tgt A)).symm

theorem quot_roof (h : W.Tor A) :
    (W.roof A).src.quot (W.roof A).ker = A := by
  simpa using congrArg Arr.tgt h.proj_roof

end Tor

end OAI.NumberTheory.BSD.RADCOM.Coh
