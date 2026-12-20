/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross

/-!
# Flat quotient lemma

A short exact sequence ending in a flat object stays short exact on
tensoring with any object admitting a flat cover.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Reg] [C.RightExact]
  {X Y Z : C.Ob} {U V : C.Cut} {f g p : C.Arr}

section
variable [C.Rectangle]

theorem Arr.Epi.mono_mul_tgt_iff (e : p.Epi)
    (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  rwₒ [Mono,
       ← (e.id_mul f.src).comap_inj,
       ← ker_comp, cylinder_comm, ker_comp, comap_bot,
       e.ker_id_mul, e.ker_id_mul,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_mul_id_full]


/-- The two cylinders intersect correctly when one quotient is flat. -/
theorem Arr.Epi.exchange_ker (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i,m,t,rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, mono_incl Y V, tgt_incl .., im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by rw [im_mul, im_id]
  rwₒ [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap, ← ker_comp,
       cylinder_comm, (s.mono_id_mul m).ker_comp, e.ker_mul_id,
       map_id_mul_full]

end

theorem ShortExact.mono_tensor_descend (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono := by
  let := regRectangle C
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (by wt)

theorem ShortExact.mul_id_of_cover (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

theorem ShortExact.mul_id_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p,rfl,e,r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y, (h.mul_id_of_flat_tgt s Y).mono.mul_flip,
   h.epi.id_mul _⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet
