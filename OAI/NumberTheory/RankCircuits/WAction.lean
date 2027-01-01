/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.WBase
public import OAI.NumberTheory.RankCircuits.Spectrum.Model

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes}

instance (M : Model S (Cp p)) : WBase M.A where
  one_le := M.unit
  norm_pow x n h := M.power x n (Nat.pos_of_ne_zero h)

lemma Action.pow_support {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (e : Action S K A) (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : e.e F U x = x) (n : ℕ) (hn : n ≠ 0) :
    e.e F ((n : ℝ) • U) (x ^ n) = x ^ n := by
  replace hn : 1 ≤ n := Nat.pos_of_ne_zero hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply e.mul F (h.smul hn') h (h.smul (by positivity)) _ ih hx
    rw [h.convex.add_smul hn'.le zero_le_one, one_smul]

namespace Model

lemma scale_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j :=
  zpow_pos (by exact_mod_cast p.property.pos) _

end Model
end OAI.NumberTheory.RankCircuits.Spectrum

namespace OAI.NumberTheory.BSD.RADCOM.Dusk
namespace Coil
open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes}
local notation "q" => (p.val : ℝ)

variable (M : Model S (Cp p)) (F : Frame S) {U U' : Set F.M}
variable {k : ℕ} {c : ℝ}

@[expose, simps]
def seg (U : Set F.M) : (ℕ → M.A) →ₗ[Cp p] (ℕ → M.A) where
  toFun x n := M.act.e F (q ^ n • U) (x n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma seg_head (U : Set F.M) (x) : seg M F U x 0 = M.act.e F U (x 0) := by simp

lemma seg_sube (h : IsCell U) (h' : IsCell U') (sub : U ⊆ U') (x) :
    seg M F U (seg M F U' x) = seg M F U x := by
  funext n
  have hp : 0 < q ^ n := by
    simpa only [zpow_natCast] using Model.scale_pos p n
  rw [seg_apply,seg_apply,seg_apply, M.act.inter F (h.smul hp) (h'.smul hp),
    ← Set.smul_set_inter₀ hp.ne', Set.inter_eq_left.mpr sub]

lemma seg_strip (U : Set F.M) (x) :
    seg M F (q • U) (strip p x) = strip p (seg M F U x) := by
  funext n
  rw [seg_apply, strip_apply, strip_apply, seg_apply, map_smul, smul_smul, pow_succ]

lemma seg_tick (h : IsCell U) {a} (ha : M.act.e F U a = a) :
    seg M F U (tick p a) = tick p a := by
  funext n
  simpa only [seg_apply,tick,Nat.cast_pow] using
    M.act.pow_support F h ha (p.val^n) (pow_ne_zero _ p.prop.ne_zero)

lemma seg_disj (h : IsCell U) (h' : IsCell U') (d : Disjoint U U')
    {x} (hx : seg M F U' x = x) : seg M F U x = 0 := by
  rw [← hx]
  funext n
  have hp : 0 < q ^ n := by
    simpa only [zpow_natCast] using Model.scale_pos p n
  rw [seg_apply, seg_apply, M.act.inter F (h.smul hp) (h'.smul hp),
    ← Set.smul_set_inter₀ hp.ne', d.inter_eq, Set.smul_set_empty, M.act.empty]
  rfl

lemma seg_next {x : ℕ → M.A} {a b} (e : x 0 = a+b)
    (ha : Prec p Height (k+1) c (seg M F U (tick p a)))
    (hb : Prec p Height (k+1) c (seg M F U (tick p b))) :
    Prec p Height k (q*c) (seg M F (q • U) (nextSeq p x a b)) ↔
      Prec p Height (k+1) c (seg M F U x) := by
  rw [nextSeq, seg_strip, layers_deep.prec_strip (by simp [e]), map_sub,map_add]
  constructor
  · intro h
    simpa using (layers_deep.prec ..).add h ((layers_deep.prec ..).add ha hb)
  · intro h
    exact (layers_deep.prec ..).sub h ((layers_deep.prec ..).add ha hb)

lemma prec_seg (h : IsCell U) {x} (hx : Prec p Height k c x) :
    Prec p Height k c (seg M F U x) := by
  have hq : 0 < q := by exact_mod_cast p.prop.pos
  induction k generalizing U c x with
  | zero => trivial
  | succ k ih =>
    induction h with
    | univ =>
      have e : seg M F Set.univ x = x := by
        funext n
        rw [seg_apply, Set.smul_set_univ₀ (pow_pos hq n).ne',M.act.univ]
      exact e.symm ▸ hx
    | empty =>
      have empty : seg M F ∅ x = 0 := by
        ext
        simp [M.act.empty]
      rw [empty]
      exact (layers_deep.prec ..).zero _

    | @cut U h w d hw hd hp =>
      have cut : IsCut U w d := ⟨h,hw,hd⟩
      let a := M.act.e F (U ∩ half w d) (x 0)
      let b := M.act.e F (U ∩ half (-w) (-d)) (x 0)
      have e : seg M F U x 0 = a + b :=
        (seg_head ..).trans (M.act.cut F cut _).symm
      have ha : Height c a := (M.contraction F cut.left _).trans hx.head
      have hb : Height c b := (M.contraction F cut.flip.left _).trans hx.head
      rw [← seg_sube M F cut.left h Set.inter_subset_left]
      refine (seg_next M F e ?_ ?_).mp
        (ih (cut.left.smul hq) (layers_deep.prec_next e hp ha hb))
      · rw [seg_tick M F cut.left (M.act.idempotent F cut.left _)]
        exact layers_deep.prec_tick _ _ ha
      · have dis : Disjoint (U ∩ half w d) (U ∩ half (-w) (-d)) := by
          rw [Set.disjoint_left]
          simp
          exact fun _ _ h _ => h.le
        rw [seg_disj M F cut.left cut.flip.left dis
          (seg_tick M F cut.flip.left (M.act.idempotent F cut.flip.left _))]
        exact (layers_deep.prec ..).zero _

end Coil
end OAI.NumberTheory.BSD.RADCOM.Dusk

namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set
open scoped Pointwise

namespace Model
variable {S : Scene} {p : Nat.Primes} (M : Model S (Cp p))

/-- If the ring coordinates determine each element, it suffices to check that
on each cell U, coordinate j projects to the scaled cell p^j • U. -/
private def actionOfGhost {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (g : ℤ → R →+* M.A) (ext : ∀ {x y}, (∀ j, g j x = g j y) → x = y)
    (proj : (F : Frame S) → Set F.M → R →ₗ[K] R)
    (coord : ∀ (F : Frame S) {U : Set F.M}, IsCell U → ∀ x j,
      g j (proj F U x) = M.act.e F (((p.val : ℝ) ^ j) • U) (g j x)) :
    Action S K R where
  e := proj
  univ F x := ext fun j => by
    rw [coord F .univ, smul_set_univ₀ (scale_pos p j).ne', M.act.univ]
  cut F _ _ _ h x := ext fun j => by
    rw [map_add, coord F h.left, coord F h.flip.left, coord F h.cell]
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne', half_smul _ _ t] using M.act.cut F (h.smul t) (g j x)
  inter F _ _ hU hV x := ext fun j => by
    have t := scale_pos p j
    rw [coord F hU, coord F hV, coord F (hU.inter hV), smul_set_inter₀ t.ne']
    exact M.act.inter F (hU.smul t) (hV.smul t) (g j x)
  one F _ h h₀ := ext fun j => by
    rw [coord F h, map_one]
    have t := scale_pos p j
    apply M.act.one F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := ext fun j => by
    rw [coord F h₃, map_mul]
    have t := scale_pos p j
    apply M.act.mul F (h₁.smul t) (h₂.smul t) (h₃.smul t)
    · rw [← smul_add]
      exact smul_set_mono h
    · rw [← coord F h₁, ha]
    · rw [← coord F h₂, hb]
  cross h _ ha := ext fun j => by
    rw [coord _ h.symm.cell]
    apply M.act.cross (h.smul (scale_pos p j))
    rw [← coord _ h.cell, ha]

private def seqAct : Action S (Cp p) (ℤ → M.A) :=
  M.actionOfGhost (Pi.evalRingHom fun _ => M.A) funext
    (fun F U => LinearMap.piMap fun j => M.act.e F (((p.val : ℝ) ^ j) • U))
    (fun _ _ _ _ _ => rfl)

private lemma seqAct_apply (F : Frame S) (U : Set F.M) (x : ℤ → M.A) (j : ℤ) :
    M.seqAct.e F U x j = M.act.e F (((p.val : ℝ) ^ j) • U) (x j) := rfl

open W

/-- Shifting a projected sequence by i scales the cell by p^i. -/
private lemma shift_e (F : Frame S) (U : Set F.M) (x : ℤ → M.A) (i : ℤ) :
    shift i (M.seqAct.e F U x) = M.seqAct.e F (((p.val : ℝ) ^ i) • U) (shift i x) := by
  ext j
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  simp [shift, seqAct_apply, smul_smul, zpow_add₀ hp]

private lemma delta_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : M.seqAct.e F U x = x) :
    M.seqAct.e F U (delta p x) = delta p x := by
  rw [delta, map_smul, map_sub, hx]
  congr 2
  -- The backward shift scales the cell by 1/p and the p-th power restores it.
  have prev : M.seqAct.e F (((p.val : ℝ) ^ (-1 : ℤ)) • U) (shift (-1) x) = shift (-1) x := by
    rw [← M.shift_e, hx]
  have support := M.seqAct.pow_support F (h.smul (scale_pos p (-1))) prev p.val p.property.ne_zero
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rwa [smul_smul, zpow_neg_one, mul_inv_cancel₀ hp, one_smul] at support

open OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

/-- On a window starting at `j`, projection starts with the cell scaled by `p ^ j`. -/
private lemma window_seqAct (F : Frame S) (U : Set F.M) (x : ℤ → M.A) (j : ℤ) :
    window j (M.seqAct.e F U x) = seg M F (((p.val : ℝ) ^ j) • U) (window j x) := by
  funext n
  have hp : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [seg_apply, window, window, seqAct_apply, zpow_add₀ hp, zpow_natCast, smul_smul, mul_comm]

private lemma seq_valid (F : Frame S) {n} {U : Set F.M} (h : IsCell U)
    {x} (hx : Valid p n x) : Valid p n (M.seqAct.e F U x) := by
  refine (valid_iff_windows p).mpr fun j => ?_
  rw [M.window_seqAct]
  exact prec_seg M F (h.smul (scale_pos p j)) ((valid_iff_windows p).mp hx j)

instance instWA : Algebra (Ainf p) (W p M.A) := (scalar M.A).toAlgebra

lemma algebraMap_apply (r : Ainf p) : algebraMap (Ainf p) (W p M.A) r = scalar M.A r := rfl

private lemma ghost_smul (j : ℤ) (r : Ainf p) (x : W p M.A) :
    ghost j (r • x) = ghost j r • ghost j x := by
  rw [Algebra.smul_def, M.algebraMap_apply, map_mul, ghost_scalar, Algebra.smul_def]

open Classical in
private def lift (F : Frame S) (U : Set F.M) : W p M.A →ₗ[Ainf p] W p M.A :=
  if h : IsCell U then {
    toFun := fun x => W.mk _ fun n => M.seq_valid F h (valid x n)
    map_add' := by
      intro x y
      apply seq_inj
      simp
    map_smul' := by
      intro r x
      ext j
      simp only [RingHom.id_apply, ghost_mk, seqAct_apply, ← ghost_eq, M.ghost_smul, map_smul]
  }
  else
    0

private lemma seq_lift (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) :
    seq (M.lift F U x) = M.seqAct.e F U (seq x) := by
  simp [lift, h]

private lemma ghost_lift (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    ghost j (M.lift F U x) = M.act.e F (((p.val : ℝ) ^ j) • U) (ghost j x) := by
  rw [ghost_eq, ghost_eq, M.seq_lift F h, seqAct_apply]

/-- Lifted action. -/
def wact : Action S (Ainf p) (W p M.A) :=
  M.actionOfGhost ghost W.ext M.lift M.ghost_lift

lemma ghost_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    ghost j (M.wact.e F U x) = M.act.e F (((p.val : ℝ) ^ j) • U) (ghost j x) :=
  M.ghost_lift F h x j

private lemma seq_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) :
    seq (M.wact.e F U x) = M.seqAct.e F U (seq x) :=
  M.seq_lift F h x

lemma window_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    window j (seq (M.wact.e F U x)) =
      seg M F (((p.val : ℝ) ^ j) • U) (window j (seq x)) := by
  rw [M.seq_e F h, M.window_seqAct]

lemma D_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x : W p M.A} (hx : M.wact.e F U x = x) :
    M.wact.e F U (D x) = D x := by
  apply seq_inj
  rw [M.seq_e F h, seq_D]
  apply M.delta_support F h
  rw [← M.seq_e F h, hx]

lemma phi_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (i : ℤ) :
    phi i (M.wact.e F U x) = M.wact.e F (((p.val : ℝ)^i) • U) (phi i x) := by
  apply seq_inj
  rw [seq_phi, M.seq_e F h, M.seq_e F (h.smul (scale_pos p i)), seq_phi]
  exact M.shift_e F U (seq x) i

namespace Symbol

variable {M} {α β : Type} (x : M.Symbol α)

def wval : (α → Ainf p) →ₐ[Ainf p] W p M.A where
  __ := W.eval x.val.toRingHom (fun _ h => x.bound _ zero_le_one h)
  commutes' r := by
    ext i
    change ghost i (W.eval _ _ _) = _
    rw [ghost_eval, algebraMap_apply, ghost_scalar]
    exact x.val.commutes (ghost i r)

lemma ghost_wval (f) (j : ℤ) :
    ghost j (x.wval f) = x.val (fun a => ghost j (f a)) := by
  simp [wval]

lemma wval_map (f : α → β) (g) :
    (x.map f).wval g = x.wval (g ∘ f) := by
  ext i
  rw [ghost_wval,ghost_wval,val_map]
  rfl

lemma phi_wval (f) (i : ℤ) :
    phi i (x.wval f) = x.wval (fun a => phi i (f a)) := by
  ext j
  rw [ghost_phi,ghost_wval,ghost_wval]
  simp

end Symbol
end Model

end OAI.NumberTheory.RankCircuits.Spectrum
