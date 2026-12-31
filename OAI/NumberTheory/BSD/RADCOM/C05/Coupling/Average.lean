/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Window
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.RackError
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Fold
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain

/-!
# Averaging the folded system over a finite window

To give the partner marker the original output grading, read width `A` at
`loc I A = A - I + I.pull P`. All summands have the same rank since the
fold forgets `I`. Wall and trailing operations commute with this translation.
Only markers shift the index, and only marker identities can lose boundary terms.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet

theorem Rack.Moves.compare
    {C : Sheet} {ι : Type} {F : Finset ι} {s t u : Rack C F} {i j k} {f g h r}
    (a : s.Moves t i j f h) (b : s.Moves u i k g r) (e : h = r) (ht : t = u) (hj : j = k)
    : s.Match i f g := by
  subst u k; exact a.matchOf b e

namespace PairData

section
variable {C : Sheet} [C.Length]

/-- A pullback square with zero Euler characteristic also covers the last object. -/
theorem full [C.Ranked] {x y z w} {f g h k : C.Arr}
    (p : IsPullback f g h k) (a : f :ₒ x ⟶ y) (b : g :ₒ x ⟶ z) (d : h :ₒ y ⟶ w)
    (len : y.rk + z.rk = x.rk + w.rk) :
    h.im ⊔ k.im = w.full := by
  have r := p.exact.rk_eq.trans_le (add_le_add_left (f.pair g).len_le_src _)
  have e : ((-h).copair k).Epi := by
    apply Arr.epi_of_le
    simpa [a.tgt, a.src, b.tgt, d.tgt, len] using r
  rw [← Arr.im_neg h, ← Arr.im_copair, e, Arr.tgt_copair, Arr.tgt_neg, d.tgt]
  exact p.right

variable (a : PairData) {I A H : HMat ℕ} {s : Finset ℕ}

/-- At a positive base, the determinant is affine on each positive ray. -/
theorem para (v : QRow ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (n : a.volume s A ≠ 0) (r : ℝ) :
    r * a.volume s (A + p • v.sq) + r * a.volume s (A + q • v.sq) =
    r * a.volume s A + r * a.volume s (A + p • v.sq + q • v.sq) := by
  have d : A.PosDefOn (a.output s) :=
    HMat.posDef_restr_iff.mp (by_contra fun h => n (HMat.detP_eq_zero.mpr h))
  have le := d.span_nonneg v
  have e {x : ℝ} (hx : 0 ≤ x) : a.volume s (A + x • v.sq) =
      a.volume s A * (1 + x / A.span (a.output s) v) := by
    have h := d.detP_restr_sub v (-x)
    rw [neg_div, sub_neg_eq_add, max_eq_left (by positivity), neg_smul, sub_neg_eq_add] at h
    exact h
  rw [add_assoc, ← add_smul, e hp, e hq, e (add_nonneg hp hq)]
  ring

/-- Move a grade from the output axes to their partners without changing the folded width. -/
def loc (I A : HMat ℕ) := A - I + I.pull a.P

theorem substitute : a.P.Allowed := by
  constructor
  · intro i j h
    rw [a.same i ((a.p.on_pairing _).1 h), a.same j ((a.p.on_pairing _).2 h)]
  · exact fun i j => a.p.entries_pairing _ _ i j

theorem shifted (s : Finset ℕ) (g : a.grade H) : a.G s (H.pull a.P) :=
  (a.mono_R.allows ⟨HMat.on_pull H (a.p.cols_pairing _),
    HMat.EntriesIn.pull g.2 (a.p.entries_pairing _ _)⟩).mono a.R_sub

theorem vloc (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    (a.D s).Valid (a.loc I A) :=
  (((a.mono_out hs).valid (v.sub (i.mono Finset.subset_union_left))).mono a.out_sub).add_mark
    (a.shifted s i)

theorem floc (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) :
    a.fold (a.loc I A) = A := by
  have l := (v.sub (i.mono Finset.subset_union_left)).on
  have g := a.shifted s i
  rw [loc, fold, half, half, HMat.onSet_add, HMat.onSet_add,
    g.onSet_true, g.onSet_false, (a.mono_out hs).onSet_eq_self l,
    (a.mono_out hs).onSet_eq_zero (by decide) l, add_zero, zero_add, ← HMat.pull_mul,
    a.valid.pairing_mul_adj, i.on.pull_diagId, sub_add_cancel]

theorem move (I A B) : a.loc I (A + B) = a.loc I A + B := by unfold loc; abel
theorem shift (I H A) : a.loc (I+H) (A+H) = a.loc I A + H.pull a.P := by
  rw [loc, loc, HMat.add_pull]; abel

theorem dom (hs : s ⊆ a.pad) : (a.finalDom s).Subdom (a.D s) := by
  rw [finalDom, WallDom.rat, ← (a.mono_out hs).dom_eq]
  exact a.k.dom_mono _ a.out_sub

theorem padDom (hs : s ⊆ a.pad) : (WallDom.rat s).Subdom (a.E s) := by
  rw [E, (a.mono_pad hs).dom_eq]

end

variable {C : Sheet} [C.Tensor] [C.Length] [C.Linear KB]

/-- Data ready to take one average. -/
structure Packet (a : PairData) (T : Tower) (Y : TensorWalls C) where
  w : a.Window
  W : Padded T C
  folded : a.Folded W Y w.scale
  tail : Padded.Trailing Y a.pad WallDom.rat

namespace Packet

variable {a : PairData} {T : Tower} {Y : TensorWalls C} (b : a.Packet T Y)

def rack (s : Finset ℕ) (A : HMat ℕ) : Rack C b.w.F :=
  .sample b.w.F fun I => b.W.X s (a.loc I A)

/-- Read each summand in the folded system. A marker adds its grade to the summand index. -/
def avg : Padded T C where
  wall s := {
    X A := (b.rack s A).total
    d p A := (b.rack s A).direct (b.rack s (A + p.wt)) fun I => b.W.d s p (a.loc I A)
  }
  mul s t A B :=
    ((b.rack s A).tensor (Y.X t B)).direct (b.rack (s ∪ t) (A + B)) fun I =>
      b.W.mul s t (a.loc I A) B
  mark s H A x :=
    (b.rack s A).shift (b.rack s (A + H)) (· + H) fun I =>
      b.W.mark s (H.pull a.P) (a.loc I A) (T.pull a.P x)

variable {s t : Finset ℕ} {A B I : HMat ℕ}

theorem d
    (i : a.grade I) (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    {p : Wall ℤ} (hp : (a.finalDom s).Step p)
    : (b.rack s A).Moves (b.rack s (A + p.wt)) I I (b.avg.d s p A) (b.W.d s p (a.loc I A)) := by
  simp only [TensorWalls.d, avg]
  refine Rack.moves_direct _ _ b.w.valid (fun _ j => ?_) i
  simp only [rack, Rack.sample, move]
  exact (b.folded.laws.laws hs).on (a.vloc j hs v) ((a.dom hs).step hp)

theorem mul
    (i : a.grade I) (hs : s ⊆ a.pad) (ht : t ⊆ a.pad) (e : Disjoint s t)
    (v : (a.finalDom s).Valid A) (w : (WallDom.rat t).Valid B)
    : ((b.rack s A).tensor (Y.X t B)).Moves (b.rack (s ∪ t) (A + B)) I I (b.avg.mul s t A B)
      (b.W.mul s t (a.loc I A) B) := by
  simp only [avg]
  refine Rack.moves_direct _ _ b.w.valid (fun _ j => ?_) i
  simp only [Rack.tensor, rack, Rack.sample, move]
  exact b.folded.laws.action.on hs ht e (a.vloc j hs v) ((a.padDom ht).valid w)

theorem wall (hs : s ⊆ a.pad) : (b.avg.wall s).Laws (a.finalDom s) where
  on v p := (b.d (a.frame.markClosed s).zero hs v p).total
  zero {A q} v p z :=
    Rack.test (b.rack s A) b.w.ne fun I hI =>
      let i := b.w.valid I hI
      (b.d i hs v p).compare (.id ..)
        ((b.folded.laws.laws hs).zero (a.vloc i hs v) ((a.dom hs).step p) z)
        (by rw [Wall.wt, z, zero_smul, add_zero]) rfl
  add {A _ _} v p q e :=
    Rack.test (b.rack s A) b.w.ne fun I hI =>
      let i := b.w.valid I hI
      (b.d i hs v ((a.frame.base.closed s).step_add p q)).compare
        ((b.d i hs (a.frame.base.step v p) q).comp (b.d i hs v p)) (by
          rw [move]
          exact (b.folded.laws.laws hs).add (a.vloc i hs v) ((a.dom hs).step p)
            ((a.dom hs).step q) e)
        (by rw [e.wt_add, add_assoc]) rfl
  comm {A _ _} v p q :=
    Rack.test (b.rack s A) b.w.ne fun I hI =>
      let i := b.w.valid I hI
      ((b.d i hs (a.frame.base.step v p) q).comp (b.d i hs v p)).compare
        ((b.d i hs (a.frame.base.step v q) p).comp (b.d i hs v q)) (by
          rw [move, move]
          exact (b.folded.laws.laws hs).comm (a.vloc i hs v) ((a.dom hs).step p)
            ((a.dom hs).step q))
        (by rw [add_right_comm]) rfl

theorem action : b.avg.toTensorWalls.RightAction a.pad a.finalDom WallDom.rat Y where
  on hs ht e v w := (b.mul (a.frame.markClosed ∅).zero hs ht e v w).total
  iso hs ht e v w := by
    simp only [avg]
    exact Rack.direct_iso _ _
      (fun _ h => (b.mul (b.w.valid _ h) hs ht e v w).piece)
      (fun _ h => b.folded.laws.action.iso hs ht e
        (a.vloc (b.w.valid _ h) hs v) ((a.padDom ht).valid w))
  mul_unit {s A} hs v := by
    refine Rack.test (b.rack s A) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have m := b.mul i hs (Finset.empty_subset _) (by simp) v a.frame.pad.zero
    rw [b.tail.unit, Rack.tensor_one] at m
    exact m.compare (.id ..) (b.folded.laws.action.mul_unit hs (a.vloc i hs v)) (by simp) rfl
  assoc {s t u A B H} hs ht hu st su tu v w z := by
    refine Rack.test (((b.rack s A).tensor (Y.X t B)).tensor (Y.X u H)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l :=
      (b.mul i (Finset.union_subset hs ht) hu (Finset.disjoint_union_left.mpr ⟨su, tu⟩)
        (a.frame.add_union v w) z).comp ((b.mul i hs ht st v w).tensor_id _)
    have r :=
      (b.mul i hs (Finset.union_subset ht hu) (Finset.disjoint_union_right.mpr ⟨st, su⟩) v
        (a.frame.pad.add_union w z)).comp ((Rack.Moves.id ..).tensor (b.tail.mul ht hu tu w z))
    rw [← Rack.tensor_assoc] at r
    exact l.compare r (by
      rw [move]
      exact b.folded.laws.action.assoc hs ht hu st su tu (a.vloc i hs v)
        ((a.padDom ht).valid w) ((a.padDom hu).valid z))
      (by rw [Finset.union_assoc, add_assoc]) rfl
  d_left {s t A B _} hs ht e v w p := by
    refine Rack.test ((b.rack s A).tensor (Y.X t B)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l := (b.mul i hs ht e (a.frame.base.step v p) w).comp ((b.d i hs v p).tensor_id _)
    have r :=
      (b.d i (Finset.union_subset hs ht) (a.frame.add_union v w) (a.frame.step_left p)).comp
        (b.mul i hs ht e v w)
    exact l.compare r (by
      rw [move, move]
      exact b.folded.laws.action.d_left hs ht e (a.vloc i hs v)
        ((a.padDom ht).valid w) ((a.dom hs).step p)) (by rw [add_right_comm]) rfl
  d_right {s t A B _} hs ht e v w p := by
    refine Rack.test ((b.rack s A).tensor (Y.X t B)) b.w.ne fun I h => ?_
    have i := b.w.valid _ h
    have l :=
      (b.mul i hs ht e v (a.frame.pad.step w p)).comp ((Rack.Moves.id ..).tensor (b.tail.d ht w p))
    have r :=
      (b.d i (Finset.union_subset hs ht) (a.frame.add_union v w) (a.frame.step_right p)).comp
        (b.mul i hs ht e v w)
    exact l.compare r (by
      rw [move]
      exact b.folded.laws.action.d_right hs ht e (a.vloc i hs v)
        ((a.padDom ht).valid w) ((a.padDom ht).step p)) (by rw [add_assoc]) rfl

theorem piece_len (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A)
    : ∀ I ∈ b.w.F, ((b.rack s A).X I).rk = b.w.scale * a.volume s A := fun _ h =>
  (b.folded.rk hs (a.vloc (b.w.valid _ h) hs v)).trans (by rw [a.floc (b.w.valid _ h) hs v])

theorem len (hs : s ⊆ a.pad) (v : (a.finalDom s).Valid A) : (b.avg.X s A).rk = a.volume s A := by
  have ne : (b.w.F.card : ℝ) ≠ 0 := by exact_mod_cast b.w.ne.card_pos.ne'
  simp only [TensorWalls.X, avg]
  rw [(b.rack s A).length (b.piece_len hs v), Window.scale, mul_inv_cancel_left₀ ne]

open OAI.NumberTheory.HeckeWeil.AR

theorem cover [C.Ranked] (hs : s ⊆ a.pad) : (b.avg.wall s).Cover (a.finalDom s) := by
  intro A p q v hp hq e n
  have pos : a.volume s A ≠ 0 := by rw [← b.len hs v, Ne, Ob.rk_eq_zero]; exact n
  have vp := a.frame.base.step v hp
  have vq := a.frame.base.step v hq
  apply le_antisymm
  · have l := (b.wall hs).on vp hq
    have r := (b.wall hs).on vq hp
    rw [add_right_comm] at r
    exact sup_le (l.tgt ▸ Arr.im_le_full _) (r.tgt ▸ Arr.im_le_full _)
  apply gap_eq_zero.mp
  apply le_antisymm _ (gap_nonneg _ _)
  refine ((b.rack s _).bound (b.piece_len hs (a.frame.base.step vp hq))
    (fun _ => False)
    (fun I h _ => ?_)).trans (by simp)
  have i := b.w.valid _ h
  have r := b.d i hs vq hp
  rw [add_right_comm] at r
  refine (b.d i hs vp hq).cover r ?_
  have on := (b.d i hs v hp).piece
  refine full ?_ on (b.d i hs v hq).piece (b.d i hs vp hq).piece ?_
  · simp only [move]
    exact b.folded.laws.lex hs (a.vloc i hs v) ((a.dom hs).step hp) ((a.dom hs).step hq) e
  · rw [b.piece_len hs vp I h, b.piece_len hs vq I h, b.piece_len hs v I h,
      b.piece_len hs (a.frame.base.step vp hq) I h, Wall.wt, Wall.wt, e.1]
    exact a.para _ hp.nonneg hq.nonneg pos b.w.scale

end Packet
end PairData
end OAI.NumberTheory.BSD.RADCOM.C05
