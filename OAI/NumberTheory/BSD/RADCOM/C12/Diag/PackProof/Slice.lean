/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Tight
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Sat
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Slicing

A sliced pack is unique up to `Same`. This avoids compatibility
requirements on the concrete recovery representatives for the two
boundary cuts.
-/

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {R S : Pack F L}
variable {s t : D.G.Slice} {x : D.G.Cut}

public theorem Sliced.obj (hs : P.Sliced s Q) : s.obj = Q.base :=
  hs.sliced.obj

public theorem Sliced.pull_iff (hs : P.Sliced s Q) (hx : x ≤ s.obj.full) :
    P.Wit (s.pull x) ↔ Q.Wit x := by
  obtain ⟨M,i,p⟩ := hs.tight
  rw [Slice.pull,tight_wit_map_iff i hs.valid.mono (by rw [← p.on.src]; exact s.p.comap_le_full x)]
  exact tight_wit_comap_iff p hs.valid.epi (Sliced.obj hs ▸ hx)

public theorem Sliced.pull (hs : P.Sliced s Q) (w : Q.Wit x) : P.Wit (s.pull x) :=
  (Sliced.pull_iff hs (by rw [Sliced.obj hs]; exact w.le)).mpr w

public theorem Sliced.ok (hs : P.Sliced s Q) : P.SliceOK s :=
  let ⟨_,i,_⟩ := hs.tight
  ⟨hs.valid, hs.sliced.host, Sliced.pull hs Q.wit_bot, i.im⟩

public theorem Sliced.over {f g} (hs : P.Sliced s Q) (ht : R.Sliced t S)
    (o : s.Over t f g) (hf : P.Graph R f) :
    Q.Graph S g := by
  obtain ⟨M,i,p⟩ := hs.tight
  obtain ⟨N,j,q⟩ := ht.tight
  obtain ⟨a,ha,ei,ep⟩ := o.sq
  apply p.cancel_epi hs.valid.epi (by rw [← Sliced.obj hs, ← Sliced.obj ht]; exact o.obj)
  rw [ep]
  apply q.graph.comp
  apply j.cancel_mono ht.valid.mono (by
    rw [← i.on.src,← j.on.src,hs.valid.i.src,ht.valid.i.src]
    exact ha)
  rw [← ei]
  exact hf.comp i.graph

private theorem same_of_slices (hs : P.Sliced s Q) (ht : P.Sliced t R) (e : s.Same t) :
    Q.Same R := by
  apply Same.of_graph
  · rw [← Sliced.obj hs]
    exact Sliced.over hs ht e.over (by rw [(Sliced.ok hs).host]; exact .id _)
  · rw [← Sliced.obj hs, e.obj]
    exact Sliced.over ht hs e.symm.over (by rw [(Sliced.ok ht).host]; exact .id _)

public theorem Sliced.congr (hs : P.Sliced s Q) (e : P.Same R) (e' : Q.Same S) :
    R.Sliced s S :=
  let ⟨M,i,p⟩ := hs.tight
  ⟨hs.valid, M, (Same.refl M).tight_congr e i, (Same.refl M).tight_congr e' p⟩

private theorem exists_factorization (h : P.SliceOK s) :
    ∃ Q M : Pack F L, M.Tight P s.i ∧ M.Tight Q s.p ∧ (P.NL → Q.NL ∧ M.NL) := by
  obtain ⟨M,i,m⟩ := h.hi.domain (h.valid.i.tgt.trans h.host) h.valid.mono
  have e : s.p.src = M.base :=
    h.valid.p.src.trans (h.valid.i.src.symm.trans i.on.src)
  have k : M.Wit s.p.ker :=
    (tight_wit_map_iff i h.valid.mono (by rw [← e]; exact s.p.ker_le_full)).mp h.lo
  obtain ⟨Q,p,q⟩ := k.range e h.valid.epi
  exact ⟨Q,M,i,p,fun n => ⟨q (m n),m n⟩⟩

private theorem spec (h : P.SliceOK s) :
    P.Sliced s (P.slice s) ∧ (P.NL → (P.slice s).NL) :=
  let ⟨Q,M,i,p,n⟩ := exists_factorization h
  Classical.epsilon_spec (p := fun Q => P.Sliced s Q ∧ (P.NL → Q.NL))
    ⟨Q,⟨h.valid,M,i,p⟩, fun a => (n a).1⟩

public theorem Sliced.whole (P : Pack F L) : P.Sliced P.base.whole P :=
  ⟨P.base.valid_whole,P,.id P,.id P⟩

public theorem Sliced.host (hs : P.Sliced s Q) : s.host = P.base := hs.sliced.host

public theorem Sliced.tgt (hs : P.Sliced s Q) : Q.tgt = D.shapes.slice P.tgt s := by
  apply D.chart_isom_eq
  rw [← show s.obj = D.η.ob Q.tgt from Sliced.obj hs]
  exact hs.sliced.unique D.chart_law (D.chart_full.slice D.chart_law (Sliced.ok hs).ok)

public theorem Sliced.push (hs : P.Sliced s Q) (a : s.lo ≤ x) (b : x ≤ s.hi) (w : P.Wit x) :
    Q.Wit (s.push x) :=
  (Sliced.pull_iff hs (hs.valid.push_le _)).mp (by rwa [hs.valid.pull_push a b])

public theorem Sliced.one : (1 : Pack F L).Sliced 1 1 := by
  have h := Sliced.whole (1 : Pack F L)
  rwa [base_one, Slice.whole_one] at h

public theorem Sliced.plus (hs : P.Sliced s Q) (ht : R.Sliced t S) :
    (P + R).Sliced (s ⊞ t) (Q + S) :=
  let ⟨_, i, p⟩ := hs.tight
  let ⟨_, j, q⟩ := ht.tight
  ⟨hs.valid.plus ht.valid, _, i.plus j, p.plus q⟩

public theorem Sliced.mul (hs : P.Sliced s Q) (ht : R.Sliced t S) :
    (P * R).Sliced (s * t) (Q * S) :=
  let ⟨_, i, p⟩ := hs.tight
  let ⟨_, j, q⟩ := ht.tight
  ⟨hs.valid.mul ht.valid, _, i.mul j, p.mul q⟩

public theorem Sliced.shift [Shifted L] (hs : P.Sliced s Q) (u) :
    (P.shift u).Sliced s (Q.shift u) :=
  let ⟨_, i, p⟩ := hs.tight
  ⟨hs.valid, _, i.shift u, p.shift u⟩

public theorem Sliced.unique {P Q Q' : Pack F L} (hs : P.Sliced s Q) (ht : P.Sliced s Q') :
    Q.Same Q' := same_of_slices hs ht hs.valid.same

public theorem Sliced.same (hs : P.Sliced s Q) (e : s.Same t) : P.Sliced t Q := by
  have o := Sliced.ok hs
  have ot : P.SliceOK t := ⟨e.tgt, e.host.symm.trans o.host, e.lo ▸ o.lo, e.hi ▸ o.hi⟩
  have ht := (spec ot).1
  exact Sliced.congr ht (.refl _) (same_of_slices ht hs e.symm)

public theorem SliceOK.sliced (h : P.SliceOK s) : P.Sliced s (P.slice s) := (spec h).1

public theorem SliceOK.tgt (h : P.SliceOK s) : (P.slice s).tgt = D.shapes.slice P.tgt s :=
  (spec h).1.tgt

public theorem SliceOK.nl (h : P.SliceOK s) : P.NL → (P.slice s).NL := (spec h).2

public theorem SliceOK.exists_tight (h : P.SliceOK s) :
    ∃ Q : Pack F L, Q.Tight P s.i ∧ Q.Tight (P.slice s) s.p ∧ (P.NL → Q.NL) :=
  let ⟨Q,M,i,p,n⟩ := exists_factorization h
  let hs : P.Sliced s Q := ⟨h.valid, M, i, p⟩
  ⟨M, i, (Same.refl M).tight_congr (hs.unique (spec h).1) p, fun a => (n a).2⟩

public theorem SliceOK.mul (h : P.SliceOK s) (k : Q.SliceOK t) : (P * Q).SliceOK (s * t) :=
  ((spec h).1.mul (spec k).1).ok

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
