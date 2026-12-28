/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.SliceDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-! Slices across ultraproduct links. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
open Filter

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {A : ∀ i, (C i).Cut}
variable [Small.{1} ι]

open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a : D.Arr} {u : D.Cut}
variable {s s' : ∀ i, (C i).Slice} {t t' : D.Slice}

namespace Slices
section
variable (h : l.Slices m s t)
include h

theorem src_obj : ∀ᶠ i in (U : Filter ι), m.src i = (s i).obj := by
  obtain ⟨_, _, a⟩ := h.mid
  filter_upwards [a.host, h.src] with i ai vi
  exact ai.tgt.symm.trans vi.p.tgt

theorem tgt_host : l.tgt = t.host := by
  obtain ⟨_, a, _⟩ := h.mid
  exact a.tgt.symm.trans h.tgt.i.tgt

theorem tgt_obj : m.tgt = t.obj := by
  obtain ⟨_, _, a⟩ := h.mid
  exact a.tgt.symm.trans h.tgt.p.tgt

theorem congr (e : ∀ᶠ i in (U : Filter ι), s i = s' i) : l.Slices m s' t := by
  obtain ⟨r, a, b⟩ := h.mid
  exact ⟨(e.and h.src).mono fun _ he => he.1 ▸ he.2, h.tgt,
    r, a.congr (e.mono fun _ hi => congrArg _ hi), b.congr (e.mono fun _ hi => congrArg _ hi)⟩

variable [F.PP]

theorem pull (q : m.Cut A u) : l.Cut (fun i => (s i).pull (A i)) (t.pull u) := by
  obtain ⟨_, a, b⟩ := h.mid
  exact a.map (b.comap q)

theorem push (q : l.Cut A u) : m.Cut (fun i => (s i).push (A i)) (t.push u) := by
  obtain ⟨_, a, b⟩ := h.mid
  exact b.map (a.comap q)

theorem lo : l.Cut (fun i => (s i).lo) t.lo :=
  h.pull (.bot _)

theorem hi : l.Cut (fun i => (s i).hi) t.hi := by
  obtain ⟨_, a, _⟩ := h.mid
  exact a.im

end

theorem whole (l : F.UPLink) :
    l.Slices l (fun i => (l.src i).whole) l.tgt.whole :=
  ⟨.of_forall fun i => by wt, by wt, l, .id l, .id l⟩

theorem plus (h : l.Slices m s t) (k : n.Slices p s' t') :
    (l.plus n).Slices (m.plus p) (fun i => s i ⊞ s' i) (t ⊞ t') := by
  obtain ⟨r, a, b⟩ := h.mid
  obtain ⟨q, c, d⟩ := k.mid
  exact ⟨(h.src.and k.src).mono fun _ hi => hi.1.plus hi.2,
    h.tgt.plus k.tgt, r.plus q, a.plus c, b.plus d⟩

section
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]
variable [∀ i, (C i).Biexact] [D.Biexact]

theorem mul (h : l.Slices m s t) (k : n.Slices p s' t') :
    (l*n).Slices (m*p) (fun i => s i * s' i) (t*t') := by
  obtain ⟨r, a, b⟩ := h.mid
  obtain ⟨q, c, d⟩ := k.mid
  exact ⟨(h.src.and k.src).mono fun _ hi => hi.1.mul hi.2,
    h.tgt.mul k.tgt, r*q, a.mul c, b.mul d⟩

end

theorem same_tgt (h : l.Slices m s t) (e : t.Same t') : l.Slices m s t' := by
  obtain ⟨r, a, b⟩ := h.mid
  have tr : r.tgt = t.mid := a.src.symm.trans h.tgt.i.src
  obtain ⟨f, hf, hi, he⟩ := e.symm.exists_preMid
  have hf' : f.inv :ₒ r.tgt ⟶ t'.mid := by wt
  refine ⟨h.src, e.tgt, r.post hf' hi.inv, ?_, ?_⟩
  · have := a.pre hf' hi.inv
    rw [hi.inv_inv] at this
    rwa [show t'.i = t.i ⊚ f by rw [he, Slice.i_preMid]]
  · have := b.pre hf' hi.inv
    rw [hi.inv_inv] at this
    rwa [show t'.p = t.p ⊚ f by rw [he, Slice.p_preMid]]

theorem post_obj {y : D.Ob} (h : l.Slices m s t) (ha : a :ₒ m.tgt ⟶ y) (j : a.Iso) :
    l.Slices (m.post ha j) s (t.postObj a) := by
  obtain ⟨r, f, g⟩ := h.mid
  exact ⟨h.src, h.tgt.postObj (ha.src.trans h.tgt_obj) j.epi, r, f, g.post ha j⟩

end Slices

/-! ## Existence -/

section
variable [F.Total] [F.MidExact]

/-- The host bound controls both the middle object and the quotient.
Choose their links with those exact sources. -/
theorem exists_slices_link (l : F.UPLink)
    (v : ∀ᶠ i in (U : Filter ι), (s i).Valid)
    (a : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host) :
    ∃ m : F.UPLink, m.src = (fun i => (s i).obj) ∧ ∃ t, l.Slices m s t := by
  have host := l.fits.congr a
  let r := F.upLink (host.of_le (v.mono fun _ vi => vi.rk_mid_le))
  let m := F.upLink (host.of_le (v.mono fun _ vi => vi.rk_obj_le))
  have f := r.arr_self l (f := fun i => (s i).i) (by
    filter_upwards [v, a] with i vi ai
    rw [ai]
    exact vi.i)
  have g := r.arr_self m (f := fun i => (s i).p) (v.mono fun _ vi => vi.p)
  exact ⟨m, rfl, ⟨l.tgt, r.tgt, m.tgt, _, _⟩, v, ⟨f.on, g.on,
    f.mono (v.mono fun _ vi => vi.mono),
    g.epi (v.mono fun _ vi => vi.epi)⟩, r, f, g⟩

end
variable [F.Total] [F.PP]

theorem exists_slices_of (l : F.UPLink)
    (v : ∀ᶠ i in (U : Filter ι), (s i).Valid) (w : t.Valid)
    (a : ∀ᶠ i in (U : Filter ι), l.src i = (s i).host)
    (b : l.tgt = t.host)
    (lo : l.Cut (fun i => (s i).lo) t.lo)
    (hi : l.Cut (fun i => (s i).hi) t.hi) :
    ∃ m : F.UPLink, m.src = (fun i => (s i).obj) ∧ l.Slices m s t := by
  obtain ⟨m, sm, u, h⟩ := l.exists_slices_link v a
  have hi' := h.hi.unique hi
  obtain ⟨f, o, j⟩ := h.tgt.exists_over_iso w (h.tgt_host.symm.trans b)
    (h.lo.unique lo) hi'
  have hf : f :ₒ m.tgt ⟶ t.obj := by rw [h.tgt_obj]; exact o.obj
  refine ⟨m.post hf j, sm, (h.post_obj hf j).same_tgt ?_⟩
  have p := h.tgt.over_postObj o.obj.src j.epi
  have q := o.comp_id (p.inv_id j rfl)
  rw [j.comp_inv] at q
  exact q.same hi'

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
